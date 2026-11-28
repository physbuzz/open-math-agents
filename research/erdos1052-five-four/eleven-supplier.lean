import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
/-!
# A bounded Wall-kernel branch

Suppose 5 is the sole repeated odd prime of a unitary-perfect n, with
exponent 4. If v₂(n) is 6 modulo 12 and 11 divides n, then v₂(n) ≤ 127.
This gives H1 of the sibling split proposed in upstream PR 42433.

The mass argument and finite successor logic adapt @aroth01's PR 34731.
The fixed roots are 13 (from the dyadic seed) and 313 (from 626).
The formalization checks the deterministic branching tree with kernel
reduction. @DPS0340 isolated this child, and @kaleidoKurt is independently
checking the wider supplier classification on the main 5⁴ branch.
-/

namespace FiveFour
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not 5, not 313, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 13 && c != 313 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A candidate `v` is harmless: outside the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N N' v : ℕ) : Bool :=
  decide (v < N) || decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 625 * X.prod ≤ 626 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 4 == 0 then 0 else if (5 ^ 2 * succProd X) % 5 ^ 4 == 0 then 1 else if (5 ^ 3 * succProd X) % 5 ^ 4 == 0 then 2 else 3

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 626 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 625 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes of `n = 2 ^ m * 5 ^ 2 * ∏ P`, `m = 2 mod 4`. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  h5 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  h61 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 13) (h61 : c ≠ 313)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h5, h61⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 4 ∣ 5 ^ a * s) : 5 ^ 4 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 626 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 625 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) * ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 626 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 625 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hn11 : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hn11 hcN, C.s1 _ hc hc2 (hn11 hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hc11, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hc11 q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  -- the roots of the forest of unknown primes
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hc11, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun h5 => C.h5 q hqP (h5 ▸ (hg q).1)) (fun h61 => C.h61 q hqP (h61 ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hc11 q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  -- class A: the least child is an open member of X
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hc11, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hc11 q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- class B: leaves with 5 | q + 1, counted by the ledger
  have hledB : ¬ 5 ^ 4 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
  -- class C: Mersenne leaves
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, h11⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact h11 (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  -- the known part
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

end FiveFour


namespace FiveFour
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

def possible (N j d : ℕ) : ℕ :=
  let w:=5^j*d
  2^(Nat.log2 (N/w)+1)*w-1


def skip (X Y f : List ℕ) (N M : ℕ) : Bool :=
  decide (N ≤ M ∧ M ≤ 2*N-1) &&
    (List.range 4).all fun j => (5^j * succProd X) % 625 == 0 ||
      (subProdsLe (N/5^j) (opens X)).all fun d => candOk X Y f N M (possible N j d)
theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : skip X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [skip, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨_,hN2⟩, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun h11 => hd (h11 ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hc11⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hc11 p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun h5 => C.h5 p hp (h5 ▸ hcp)) (fun h61 => C.h61 p hp (h61 ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hc11 p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hc11⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hc11 p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hj3 : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩

  have wpos : 0 < 5^j*d := Nat.pos_of_ne_zero (hjd ▸ hu0)
  have hw : 5^j*d ≤ N := by
    have sm:=Nat.mul_le_mul_right (5^j*d) (Nat.pow_le_pow_right (by decide : 0<2) hi1)
    rw [hjd] at hiu
    norm_num only [pow_one] at sm
    omega
  have hmem:=mem_subProdsLe (N/5^j) (opens X) (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1)
    d hdD ((Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [mul_comm] using hw))
  have entry:=hall j (List.mem_range.mpr hj3)
  rw [Bool.or_eq_true] at entry
  rcases entry with full|entry
  · have paid : 5 ^ 4 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp full)
    have h4:=prod_mul_dvd hXP hXn (T:={p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (paid.trans ((Nat.mul_dvd_mul_right hjdvd _).trans h4))
  · have chk:=List.all_eq_true.mp entry d hmem
    have hv : possible N j d=p := by
      dsimp only [possible]
      rw [pow_window wpos hw (show p+1=2^i*(5^j*d) by simpa [hjd] using hiu) (by omega) (by omega)]
      omega
    rw [hv] at chk
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at chk
    rcases chk with (((ht|ht)|ht)|ht)|⟨f,_,⟨hf1,hfp⟩,hmod⟩
    · omega
    · omega
    · exact hpX ht
    · exact hY p ht hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
end FiveFour


namespace FiveFour
inductive Tree where
  | stop
  | move (m : ℕ) (next : Tree)
  | split (m : ℕ) (yes no : Tree)
  | hole (i : ℕ)

def test (f : List ℕ) (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Tree → Bool
  | .stop => upOk X || lowOk X N
  | .move m next => skip X Y f N m && test f holes X Y m next
  | .split m yes no => skip X Y f N m && decide (m ∉ X) &&
      test f holes (m::X) Y (m+1) yes && test f holes X (m::Y) (m+1) no
  | .hole i => holes[i]? == some (X,Y,N)

theorem sound {P : Finset ℕ} {m₀ : ℕ} (C : Ctx P m₀) (f : List ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ z ∈ holes, St P z.1 z.2.1 z.2.2 → False) (t : Tree) :
    ∀ (X Y : List ℕ) (N : ℕ), St P X Y N → test f holes X Y N t=true → False := by
  induction t with
  | stop =>
    intro X Y N st chk
    simp only [test,Bool.or_eq_true,decide_eq_true_eq] at chk
    rcases chk with high|low
    · exact up_kill C st high
    · exact low_kill C st low
  | move m t ih =>
    intro X Y N st chk
    simp only [test,Bool.and_eq_true] at chk
    obtain ⟨sk,nt⟩:=chk
    exact ih X Y m (extend C st sk) nt
  | split m yes no iy ino =>
    intro X Y N st chk
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at chk
    obtain ⟨⟨⟨sk,out⟩,cy⟩,cn⟩:=chk
    have next:=extend C st sk
    by_cases hm : m ∈ P
    · apply iy (m::X) Y (m+1) _ cy
      refine ⟨fun q h => (List.mem_cons.mp h).elim (fun e => e ▸ hm) (st.1 q),
        List.nodup_cons.mpr ⟨out,st.2.1⟩,st.2.2.1,?_⟩
      intro q hq hlt
      by_cases eq : q=m
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons.mpr (Or.inr (next.2.2.2 q hq (by omega)))
    · apply ino X (m::Y) (m+1) _ cn
      refine ⟨st.1,st.2.1,fun q h => (List.mem_cons.mp h).elim (fun e => e ▸ hm) (st.2.2.1 q),?_⟩
      intro q hq hlt
      exact next.2.2.2 q hq (by by_contra! e; exact hm ((show m=q by omega) ▸ hq))
  | hole i =>
    intro X Y N st chk
    change (holes[i]? == some (X,Y,N))=true at chk
    exact hholes (X,Y,N) (List.mem_of_getElem? (beq_iff_eq.mp chk)) st
end FiveFour


namespace FiveFour.Supplier11
private def f : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,103,107,109,113,127,131,137,139,149,151,167,173,181,191,193,199,211,223,227,229,233,269,277,281,313,317,337,347,367,383,397,419,421,499,563,577,587,643,683,743,757,761,887,967,1051,1171,1213,1259,1319,1321,1381,1447,1451,1471,1483,1531,1567,1783,2063,2647,2731,2819,2833,3067,3109,3209,4027,4159,4787,5197,5879,7247,7417,8941,9241,9689,9851,21407,33601,33773]
private def tree20 : Tree := (.split 757 (.split 991 .stop (.move 1983 (.move 3965 (.split 3967 .stop (.move 7935 (.split 8191 .stop (.move 16383 (.split 24223 (.move 48447 (.split 63487 (.move 126975 (.split 131071 (.move 262143 (.move 524285 .stop)) (.move 262143 .stop))) (.move 126975 (.split 131071 (.split 253951 .stop .stop) (.split 253951 .stop .stop))))) (.split 46933 (.move 93867 (.split 131071 (.move 262143 .stop) .stop)) (.split 63487 (.move 126975 .stop) (.move 126975 .stop))))))))))) (.split 991 (.move 1983 (.move 3965 (.split 7927 (.split 8191 (.split 16381 (.move 32763 (.move 65525 (.move 131049 .stop))) (.move 32763 (.move 65525 (.move 131049 .stop)))) (.move 16383 (.move 32765 (.move 65529 .stop)))) (.split 8191 (.split 16381 (.move 32763 (.move 65525 .stop)) (.move 32763 (.move 65525 .stop))) (.move 16383 (.move 32765 .stop)))))) (.move 1983 (.move 3965 (.split 3967 (.split 7933 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop))) (.move 7935 .stop))))))
private def holes20 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check20 : test f holes20 [379,31,19,3,7,11,13,79,157,313] [151,127,109,61,43,37] 380 tree20=true := by decide +kernel
private theorem branch20 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [379,31,19,3,7,11,13,79,157,313] [151,127,109,61,43,37] 380) : False := by
  apply sound C f holes20 _ tree20 _ _ _ st check20
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree164 : Tree := (.move 4294967295 (.move 8589934589 (.move 17179869177 (.move 34359738353 (.move 68719476705 (.split 137437872127 .stop .stop))))))
private def holes164 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check164 : test f holes164 [2147483647,1272971263,57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648 tree164=true := by decide +kernel
private theorem branch164 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2147483647,1272971263,57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648) : False := by
  apply sound C f holes164 _ tree164 _ _ _ st check164
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree172 : Tree := (.move 4294967295 (.move 8589934589 (.move 17179869177 (.move 34359738353 .stop))))
private def holes172 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check172 : test f holes172 [1272971263,57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2147483647,260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648 tree172=true := by decide +kernel
private theorem branch172 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1272971263,57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2147483647,260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648) : False := by
  apply sound C f holes172 _ tree172 _ _ _ st check172
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree178 : Tree := (.move 4294967295 (.split 5091844993 (.move 10183689987 (.move 20367379973 .stop)) (.move 10183689987 (.move 20367379973 .stop))))
private def holes178 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check178 : test f holes178 [2147483647,57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648 tree178=true := by decide +kernel
private theorem branch178 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2147483647,57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648) : False := by
  apply sound C f holes178 _ tree178 _ _ _ st check178
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree186 : Tree := (.move 4294967295 (.split 5091844993 (.move 10183689987 .stop) (.move 10183689987 .stop)))
private def holes186 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check186 : test f holes186 [57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2147483647,1272971263,260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648 tree186=true := by decide +kernel
private theorem branch186 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2147483647,1272971263,260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648) : False := by
  apply sound C f holes186 _ tree186 _ _ _ st check186
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree199 : Tree := (.split 2147483647 (.move 4294967295 (.move 8589934589 (.split 14730389503 .stop .stop))) (.move 4294967295 (.move 8589934589 .stop)))
private def holes199 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check199 : test f holes199 [2080366303,1272971263,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2080366304 tree199=true := by decide +kernel
private theorem branch199 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2080366303,1272971263,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2080366304) : False := by
  apply sound C f holes199 _ tree199 _ _ _ st check199
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree208 : Tree := (.split 2147483647 (.move 4294967295 (.move 8589934589 .stop)) (.move 4294967295 (.move 8589934589 .stop)))
private def holes208 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check208 : test f holes208 [1272971263,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2080366303,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2080366304 tree208=true := by decide +kernel
private theorem branch208 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1272971263,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2080366303,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2080366304) : False := by
  apply sound C f holes208 _ tree208 _ _ _ st check208
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree217 : Tree := (.move 4294967295 (.split 5091844993 (.move 10183689987 .stop) (.move 10183689987 .stop)))
private def holes217 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check217 : test f holes217 [2147483647,2080366303,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648 tree217=true := by decide +kernel
private theorem branch217 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2147483647,2080366303,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648) : False := by
  apply sound C f holes217 _ tree217 _ _ _ st check217
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree223 : Tree := (.move 4294967295 (.split 5091844993 .stop .stop))
private def holes223 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check223 : test f holes223 [2080366303,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2147483647,1272971263,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648 tree223=true := by decide +kernel
private theorem branch223 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2080366303,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2147483647,1272971263,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147483648) : False := by
  apply sound C f holes223 _ tree223 _ _ _ st check223
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree227 : Tree := (.split 2147483647 (.move 4294967295 (.split 5091844993 (.move 10183689987 .stop) (.move 10183689987 .stop))) (.move 4294967295 .stop))
private def holes227 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check227 : test f holes227 [65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2080366303,1272971263,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2080366304 tree227=true := by decide +kernel
private theorem branch227 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2080366303,1272971263,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2080366304) : False := by
  apply sound C f holes227 _ tree227 _ _ _ st check227
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree237 : Tree := (.move 260045789 (.split 260045791 (.move 520091583 (.move 1040183165 .stop)) (.move 520091583 (.move 1040183165 .stop))))
private def holes237 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check237 : test f holes237 [8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [65011447,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 130022895 tree237=true := by decide +kernel
private theorem branch237 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [65011447,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 130022895) : False := by
  apply sound C f holes237 _ tree237 _ _ _ st check237
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree250 : Tree := (.split 57540583 .stop (.move 115081167 (.move 230162333 (.move 460324665 (.move 920649329 (.split 1272815743 .stop .stop))))))
private def holes250 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check250 : test f holes250 [32505727,9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree250=true := by decide +kernel
private theorem branch250 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [32505727,9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes250 _ tree250 _ _ _ st check250
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree262 : Tree := (.move 115081167 (.move 230162333 (.move 460324665 (.move 920649329 (.split 1073733343 (.split 1272815743 .stop .stop) .stop)))))
private def holes262 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check262 : test f holes262 [33554167,9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,32505727,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584 tree262=true := by decide +kernel
private theorem branch262 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,32505727,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584) : False := by
  apply sound C f holes262 _ tree262 _ _ _ st check262
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree272 : Tree := (.move 115081167 (.move 230162333 (.move 460324665 (.move 920649329 .stop))))
private def holes272 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check272 : test f holes272 [57540583,9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,32505727,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584 tree272=true := by decide +kernel
private theorem branch272 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [57540583,9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,32505727,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584) : False := by
  apply sound C f holes272 _ tree272 _ _ _ st check272
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree277 : Tree := (.move 115081167 (.move 230162333 (.move 460324665 .stop)))
private def holes277 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check277 : test f holes277 [9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,33554167,32505727,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584 tree277=true := by decide +kernel
private theorem branch277 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,33554167,32505727,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584) : False := by
  apply sound C f holes277 _ tree277 _ _ _ st check277
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree284 : Tree := (.split 57540583 (.move 115081167 (.move 230162333 .stop)) (.move 115081167 (.move 230162333 .stop)))
private def holes284 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check284 : test f holes284 [33554167,32505727,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree284=true := by decide +kernel
private theorem branch284 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,32505727,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes284 _ tree284 _ _ _ st check284
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree291 : Tree := (.split 57540583 (.move 115081167 (.move 230162333 .stop)) (.move 115081167 (.move 230162333 .stop)))
private def holes291 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check291 : test f holes291 [32505727,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree291=true := by decide +kernel
private theorem branch291 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [32505727,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes291 _ tree291 _ _ _ st check291
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree299 : Tree := (.split 57540583 (.move 115081167 (.move 230162333 .stop)) (.move 115081167 (.move 230162333 .stop)))
private def holes299 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check299 : test f holes299 [33554167,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [32505727,9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree299=true := by decide +kernel
private theorem branch299 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [32505727,9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes299 _ tree299 _ _ _ st check299
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree306 : Tree := (.split 57540583 (.move 115081167 .stop) (.move 115081167 .stop))
private def holes306 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check306 : test f holes306 [7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,32505727,9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree306=true := by decide +kernel
private theorem branch306 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,32505727,9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes306 _ tree306 _ _ _ st check306
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree318 : Tree := (.move 130022895 (.move 260045789 (.move 520091577 (.move 1040183153 .stop))))
private def holes318 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check318 : test f holes318 [65011447,33554167,9943873,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448 tree318=true := by decide +kernel
private theorem branch318 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [65011447,33554167,9943873,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448) : False := by
  apply sound C f holes318 _ tree318 _ _ _ st check318
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree323 : Tree := (.move 130022895 (.move 260045789 (.split 260045791 (.move 520091583 .stop) (.move 520091583 .stop))))
private def holes323 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check323 : test f holes323 [33554167,9943873,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [65011447,16252861,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448 tree323=true := by decide +kernel
private theorem branch323 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,9943873,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [65011447,16252861,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448) : False := by
  apply sound C f holes323 _ tree323 _ _ _ st check323
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree330 : Tree := (.split 65011447 (.move 130022895 (.move 260045789 (.move 520091577 .stop))) (.move 130022895 (.move 260045789 .stop)))
private def holes330 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check330 : test f holes330 [9943873,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,16252861,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree330=true := by decide +kernel
private theorem branch330 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9943873,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,16252861,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes330 _ tree330 _ _ _ st check330
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree341 : Tree := (.move 67108335 (.move 134216669 (.move 268433337 .stop)))
private def holes341 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check341 : test f holes341 [33554167,16252861,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree341=true := by decide +kernel
private theorem branch341 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,16252861,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes341 _ tree341 _ _ _ st check341
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree345 : Tree := (.move 67108335 (.move 134216669 (.move 268433337 .stop)))
private def holes345 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check345 : test f holes345 [16252861,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree345=true := by decide +kernel
private theorem branch345 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16252861,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes345 _ tree345 _ _ _ st check345
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree351 : Tree := (.split 65011447 (.move 130022895 .stop) (.move 130022895 .stop))
private def holes351 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check351 : test f holes351 [33554167,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree351=true := by decide +kernel
private theorem branch351 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes351 _ tree351 _ _ _ st check351
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree356 : Tree := (.split 65011447 (.move 130022895 .stop) (.move 130022895 .stop))
private def holes356 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check356 : test f holes356 [8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,16252861,9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree356=true := by decide +kernel
private theorem branch356 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,16252861,9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes356 _ tree356 _ _ _ st check356
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree364 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 .stop)) (.move 67108335 (.move 134216669 .stop)))
private def holes364 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check364 : test f holes364 [32505727,9943873,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728 tree364=true := by decide +kernel
private theorem branch364 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [32505727,9943873,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728) : False := by
  apply sound C f holes364 _ tree364 _ _ _ st check364
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree371 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 .stop)) (.move 67108335 .stop))
private def holes371 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check371 : test f holes371 [9943873,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [32505727,8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728 tree371=true := by decide +kernel
private theorem branch371 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9943873,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [32505727,8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728) : False := by
  apply sound C f holes371 _ tree371 _ _ _ st check371
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree379 : Tree := (.split 33554167 (.move 67108335 .stop) (.move 67108335 .stop))
private def holes379 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check379 : test f holes379 [32505727,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728 tree379=true := by decide +kernel
private theorem branch379 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [32505727,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728) : False := by
  apply sound C f holes379 _ tree379 _ _ _ st check379
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree384 : Tree := (.split 33554167 (.move 67108335 .stop) (.move 67108335 .stop))
private def holes384 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check384 : test f holes384 [4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [32505727,9943873,8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728 tree384=true := by decide +kernel
private theorem branch384 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [32505727,9943873,8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728) : False := by
  apply sound C f holes384 _ tree384 _ _ _ st check384
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree395 : Tree := (.split 67108351 (.move 134216703 (.move 268433405 .stop)) (.move 134216703 (.move 268433405 .stop)))
private def holes395 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check395 : test f holes395 [57540583,16252861,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584 tree395=true := by decide +kernel
private theorem branch395 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [57540583,16252861,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584) : False := by
  apply sound C f holes395 _ tree395 _ _ _ st check395
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree402 : Tree := (.split 67108351 (.move 134216703 (.move 268433405 .stop)) (.move 134216703 .stop))
private def holes402 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check402 : test f holes402 [16252861,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584 tree402=true := by decide +kernel
private theorem branch402 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16252861,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584) : False := by
  apply sound C f holes402 _ tree402 _ _ _ st check402
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree411 : Tree := (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop))
private def holes411 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check411 : test f holes411 [65011447,57540583,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448 tree411=true := by decide +kernel
private theorem branch411 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [65011447,57540583,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448) : False := by
  apply sound C f holes411 _ tree411 _ _ _ st check411
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree416 : Tree := (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop))
private def holes416 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check416 : test f holes416 [57540583,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [65011447,16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448 tree416=true := by decide +kernel
private theorem branch416 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [57540583,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [65011447,16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448) : False := by
  apply sound C f holes416 _ tree416 _ _ _ st check416
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree422 : Tree := (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop))
private def holes422 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check422 : test f holes422 [65011447,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448 tree422=true := by decide +kernel
private theorem branch422 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [65011447,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448) : False := by
  apply sound C f holes422 _ tree422 _ _ _ st check422
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree427 : Tree := (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop))
private def holes427 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check427 : test f holes427 [9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [65011447,57540583,16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448 tree427=true := by decide +kernel
private theorem branch427 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [65011447,57540583,16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 65011448) : False := by
  apply sound C f holes427 _ tree427 _ _ _ st check427
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree435 : Tree := (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop))
private def holes435 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check435 : test f holes435 [57540583,16252861,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584 tree435=true := by decide +kernel
private theorem branch435 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [57540583,16252861,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584) : False := by
  apply sound C f holes435 _ tree435 _ _ _ st check435
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree440 : Tree := (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop))
private def holes440 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check440 : test f holes440 [16252861,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,9943873,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584 tree440=true := by decide +kernel
private theorem branch440 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16252861,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,9943873,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584) : False := by
  apply sound C f holes440 _ tree440 _ _ _ st check440
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree445 : Tree := (.move 32505723 (.split 57540583 (.split 65011447 .stop .stop) .stop))
private def holes445 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check445 : test f holes445 [8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,9943873,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862 tree445=true := by decide +kernel
private theorem branch445 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,9943873,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862) : False := by
  apply sound C f holes445 _ tree445 _ _ _ st check445
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree453 : Tree := (.split 32505727 (.split 57540583 .stop .stop) (.split 57540583 .stop .stop))
private def holes453 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check453 : test f holes453 [9943873,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 19887747 tree453=true := by decide +kernel
private theorem branch453 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9943873,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 19887747) : False := by
  apply sound C f holes453 _ tree453 _ _ _ st check453
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree460 : Tree := (.move 19887747 (.split 32505727 (.split 57540583 .stop .stop) (.split 57540583 .stop .stop)))
private def holes460 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check460 : test f holes460 [7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,8126431,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874 tree460=true := by decide +kernel
private theorem branch460 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,8126431,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874) : False := by
  apply sound C f holes460 _ tree460 _ _ _ st check460
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree470 : Tree := (.split 16252861 (.move 32505723 (.move 65011445 .stop)) (.move 32505723 (.move 65011445 .stop)))
private def holes470 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check470 : test f holes470 [9943873,8126431,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874 tree470=true := by decide +kernel
private theorem branch470 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9943873,8126431,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874) : False := by
  apply sound C f holes470 _ tree470 _ _ _ st check470
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree477 : Tree := (.split 16252861 (.move 32505723 (.move 65011445 .stop)) (.move 32505723 (.move 65011445 .stop)))
private def holes477 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check477 : test f holes477 [8126431,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874 tree477=true := by decide +kernel
private theorem branch477 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126431,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874) : False := by
  apply sound C f holes477 _ tree477 _ _ _ st check477
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree485 : Tree := (.move 19887747 (.split 32505727 .stop .stop))
private def holes485 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check485 : test f holes485 [9943873,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874 tree485=true := by decide +kernel
private theorem branch485 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9943873,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874) : False := by
  apply sound C f holes485 _ tree485 _ _ _ st check485
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree489 : Tree := (.move 19887747 (.split 32505727 .stop .stop))
private def holes489 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check489 : test f holes489 [3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,8126431,7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874 tree489=true := by decide +kernel
private theorem branch489 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,8126431,7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874) : False := by
  apply sound C f holes489 _ tree489 _ _ _ st check489
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree497 : Tree := (.move 32505723 (.split 33554167 (.move 67108335 .stop) (.move 67108335 .stop)))
private def holes497 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check497 : test f holes497 [16252861,9943873,8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862 tree497=true := by decide +kernel
private theorem branch497 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16252861,9943873,8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862) : False := by
  apply sound C f holes497 _ tree497 _ _ _ st check497
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree503 : Tree := (.move 32505723 (.split 33554167 (.split 65011447 .stop .stop) (.split 65011447 .stop .stop)))
private def holes503 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check503 : test f holes503 [9943873,8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862 tree503=true := by decide +kernel
private theorem branch503 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9943873,8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862) : False := by
  apply sound C f holes503 _ tree503 _ _ _ st check503
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree512 : Tree := (.move 32505723 (.split 33554167 (.move 67108335 .stop) (.move 67108335 .stop)))
private def holes512 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check512 : test f holes512 [16252861,8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862 tree512=true := by decide +kernel
private theorem branch512 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16252861,8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862) : False := by
  apply sound C f holes512 _ tree512 _ _ _ st check512
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree518 : Tree := (.move 32505723 .stop)
private def holes518 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check518 : test f holes518 [8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,9943873,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862 tree518=true := by decide +kernel
private theorem branch518 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,9943873,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862) : False := by
  apply sound C f holes518 _ tree518 _ _ _ st check518
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree521 : Tree := (.move 19887747 (.split 32505727 .stop .stop))
private def holes521 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check521 : test f holes521 [9943873,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874 tree521=true := by decide +kernel
private theorem branch521 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9943873,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874) : False := by
  apply sound C f holes521 _ tree521 _ _ _ st check521
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree525 : Tree := (.move 19887747 (.split 32505727 .stop .stop))
private def holes525 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check525 : test f holes525 [4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,8126431,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874 tree525=true := by decide +kernel
private theorem branch525 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,8126431,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874) : False := by
  apply sound C f holes525 _ tree525 _ _ _ st check525
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree531 : Tree := (.split 16252861 (.move 32505723 .stop) (.move 32505723 .stop))
private def holes531 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check531 : test f holes531 [9943873,8126431,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874 tree531=true := by decide +kernel
private theorem branch531 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9943873,8126431,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874) : False := by
  apply sound C f holes531 _ tree531 _ _ _ st check531
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree536 : Tree := (.split 16252861 (.move 32505723 .stop) (.move 32505723 .stop))
private def holes536 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check536 : test f holes536 [8126431,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,4194271,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874 tree536=true := by decide +kernel
private theorem branch536 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126431,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [9943873,4194271,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 9943874) : False := by
  apply sound C f holes536 _ tree536 _ _ _ st check536
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree541 : Tree := (.split 9943873 (.move 19887747 .stop) (.move 19887747 .stop))
private def holes541 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check541 : test f holes541 [253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,4194271,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126432 tree541=true := by decide +kernel
private theorem branch541 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,4194271,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126432) : False := by
  apply sound C f holes541 _ tree541 _ _ _ st check541
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree135 : Tree := (.split 507901 .stop (.split 524287 .stop (.split 1048447 .stop (.move 2096895 (.split 3596287 (.split 4194271 (.split 7192573 (.split 8126431 (.split 9943873 .stop (.split 16252861 .stop (.move 32505723 (.split 33554167 .stop (.split 57540583 (.split 65011447 .stop (.move 130022895 (.move 260045789 (.split 260045791 .stop (.move 520091583 (.move 1040183165 (.split 1272971263 (.split 2147483647 (.hole 0) (.hole 1)) (.split 2147483647 (.hole 2) (.hole 3))))))))) (.split 65011447 (.move 130022895 (.move 260045789 (.move 520091577 (.move 1040183153 (.split 1272971263 (.split 2080366303 (.hole 4) (.hole 5)) (.split 2080366303 (.split 2147483647 (.hole 6) (.hole 7)) (.hole 8))))))) (.move 130022895 (.hole 9)))))))) (.split 9943873 (.move 19887747 (.split 32505727 (.split 33554167 .stop (.hole 10)) (.split 33554167 (.split 57540583 .stop (.hole 11)) (.split 57540583 (.hole 12) (.hole 13))))) (.move 19887747 (.split 32505727 (.split 33554167 (.hole 14) (.hole 15)) (.split 33554167 (.hole 16) (.hole 17)))))) (.split 8126431 (.split 9943873 (.split 16252861 .stop (.move 32505723 (.split 33554167 (.split 65011447 (.hole 18) (.hole 19)) (.hole 20)))) (.split 16252861 (.move 32505723 (.split 33554167 (.hole 21) (.hole 22))) (.move 32505723 (.split 33554167 (.hole 23) (.hole 24))))) (.split 9943873 (.move 19887747 (.split 32505727 (.hole 25) (.hole 26))) (.move 19887747 (.split 32505727 (.hole 27) (.hole 28)))))) (.split 7192573 (.split 8126431 (.split 9943873 (.split 16252861 (.move 32505723 (.split 57540583 (.hole 29) (.hole 30))) (.move 32505723 (.split 57540583 (.split 65011447 (.hole 31) (.hole 32)) (.split 65011447 (.hole 33) (.hole 34))))) (.split 16252861 (.move 32505723 (.split 57540583 (.hole 35) (.hole 36))) (.hole 37))) (.split 9943873 (.move 19887747 (.hole 38)) (.hole 39))) (.split 8126431 (.split 9943873 (.hole 40) (.hole 41)) (.split 9943873 (.hole 42) (.hole 43))))) (.split 4194271 (.split 8126431 (.split 9943873 (.split 16252861 (.hole 44) (.hole 45)) (.split 16252861 (.hole 46) (.hole 47))) (.split 9943873 (.hole 48) (.hole 49))) (.split 8126431 (.split 9943873 (.hole 50) (.hole 51)) (.hole 52))))))))
private def holes135 : List (List ℕ × List ℕ × ℕ) := [([2147483647,1272971263,57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2147483648),([1272971263,57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[2147483647,260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2147483648),([2147483647,57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1272971263,260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2147483648),([57540583,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[2147483647,1272971263,260045791,65011447,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2147483648),([2080366303,1272971263,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2080366304),([1272971263,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[2080366303,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2080366304),([2147483647,2080366303,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1272971263,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2147483648),([2080366303,65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[2147483647,1272971263,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2147483648),([65011447,8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[2080366303,1272971263,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2080366304),([8126431,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[65011447,57540583,33554167,16252861,9943873,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],130022895),([32505727,9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[33554167,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([33554167,9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[57540583,32505727,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],57540584),([57540583,9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[33554167,32505727,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],57540584),([9943873,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[57540583,33554167,32505727,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],57540584),([33554167,32505727,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([32505727,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[33554167,9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([33554167,7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[32505727,9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([7192573,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[33554167,32505727,9943873,8126431,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([65011447,33554167,9943873,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[16252861,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],65011448),([33554167,9943873,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[65011447,16252861,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],65011448),([9943873,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[33554167,16252861,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([33554167,16252861,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([16252861,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[33554167,9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([33554167,8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[16252861,9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([8126431,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[33554167,16252861,9943873,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([32505727,9943873,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],32505728),([9943873,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[32505727,8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],32505728),([32505727,4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[9943873,8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],32505728),([4194271,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[32505727,9943873,8126431,7192573,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],32505728),([57540583,16252861,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],57540584),([16252861,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[57540583,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],57540584),([65011447,57540583,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],65011448),([57540583,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[65011447,16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],65011448),([65011447,9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[57540583,16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],65011448),([9943873,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[65011447,57540583,16252861,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],65011448),([57540583,16252861,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[9943873,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],57540584),([16252861,8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[57540583,9943873,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],57540584),([8126431,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[16252861,9943873,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16252862),([9943873,7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[8126431,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],19887747),([7192573,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[9943873,8126431,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],9943874),([9943873,8126431,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],9943874),([8126431,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[9943873,7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],9943874),([9943873,3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[8126431,7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],9943874),([3596287,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[9943873,8126431,7192573,4194271,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],9943874),([16252861,9943873,8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16252862),([9943873,8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[16252861,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16252862),([16252861,8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[9943873,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16252862),([8126431,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[16252861,9943873,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16252862),([9943873,4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[8126431,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],9943874),([4194271,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[9943873,8126431,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],9943874),([9943873,8126431,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],9943874),([8126431,253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[9943873,4194271,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],9943874),([253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[8126431,4194271,3596287,1048447,524287,507901,262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126432)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check135 : test f holes135 [253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 262112 tree135=true := by decide +kernel
private theorem branch135 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 262112) : False := by
  apply sound C f holes135 _ tree135 _ _ _ st check135
  intro z hz
  simp only [holes135,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch164 C
  · exact branch172 C
  · exact branch178 C
  · exact branch186 C
  · exact branch199 C
  · exact branch208 C
  · exact branch217 C
  · exact branch223 C
  · exact branch227 C
  · exact branch237 C
  · exact branch250 C
  · exact branch262 C
  · exact branch272 C
  · exact branch277 C
  · exact branch284 C
  · exact branch291 C
  · exact branch299 C
  · exact branch306 C
  · exact branch318 C
  · exact branch323 C
  · exact branch330 C
  · exact branch341 C
  · exact branch345 C
  · exact branch351 C
  · exact branch356 C
  · exact branch364 C
  · exact branch371 C
  · exact branch379 C
  · exact branch384 C
  · exact branch395 C
  · exact branch402 C
  · exact branch411 C
  · exact branch416 C
  · exact branch422 C
  · exact branch427 C
  · exact branch435 C
  · exact branch440 C
  · exact branch445 C
  · exact branch453 C
  · exact branch460 C
  · exact branch470 C
  · exact branch477 C
  · exact branch485 C
  · exact branch489 C
  · exact branch497 C
  · exact branch503 C
  · exact branch512 C
  · exact branch518 C
  · exact branch521 C
  · exact branch525 C
  · exact branch531 C
  · exact branch536 C
  · exact branch541 C
private def tree547 : Tree := (.split 524221 .stop (.split 524287 .stop (.split 602143 .stop (.move 1204287 (.move 2408573 (.split 3596287 (.split 4194271 (.split 7192573 (.move 14385147 (.move 28770293 (.split 33554167 (.split 57540583 (.move 115081167 .stop) (.move 115081167 .stop)) (.split 57540583 .stop .stop)))) (.move 14385147 (.move 28770293 (.split 33554167 (.move 67108335 .stop) (.move 67108335 .stop))))) (.split 7192573 (.split 8126401 (.split 16252801 (.move 32505603 (.split 57540583 .stop .stop)) (.move 32505603 .stop)) (.move 16252803 (.move 32505605 .stop))) (.split 8126401 (.split 16252801 (.move 32505603 .stop) (.move 32505603 .stop)) (.move 16252803 (.move 32505605 .stop))))) (.split 4194271 (.move 8388543 (.move 16777085 (.split 27871231 .stop .stop))) (.split 8126401 (.split 16252801 (.move 32505603 .stop) .stop) (.move 16252803 .stop)))))))))
private def holes547 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check547 : test f holes547 [262111,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 262112 tree547=true := by decide +kernel
private theorem branch547 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [262111,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 262112) : False := by
  apply sound C f holes547 _ tree547 _ _ _ st check547
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree620 : Tree := (.split 4194271 .stop (.move 8388543 (.move 16777085 (.split 16777183 (.move 33554367 (.split 67108351 (.move 134216703 .stop) (.split 115080337 .stop .stop))) (.move 33554367 (.split 67108351 (.move 134216703 .stop) .stop))))))
private def holes620 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check620 : test f holes620 [1048447,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,2096893,1048573,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree620=true := by decide +kernel
private theorem branch620 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048447,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,2096893,1048573,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes620 _ tree620 _ _ _ st check620
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree639 : Tree := (.split 3596287 .stop (.split 4194271 .stop (.move 8388543 (.move 16777085 (.move 33554169 (.move 67108337 .stop))))))
private def holes639 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check639 : test f holes639 [1048573,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2097147 tree639=true := by decide +kernel
private theorem branch639 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048573,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2097147) : False := by
  apply sound C f holes639 _ tree639 _ _ _ st check639
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree652 : Tree := (.move 14385147 (.split 16777183 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop)))
private def holes652 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check652 : test f holes652 [7192573,4194271,3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree652=true := by decide +kernel
private theorem branch652 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,4194271,3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes652 _ tree652 _ _ _ st check652
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree660 : Tree := (.move 14385147 (.split 16777183 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop)))
private def holes660 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check660 : test f holes660 [4194271,3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree660=true := by decide +kernel
private theorem branch660 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes660 _ tree660 _ _ _ st check660
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree669 : Tree := (.move 14385147 (.split 16777183 (.move 33554367 .stop) (.move 33554367 .stop)))
private def holes669 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check669 : test f holes669 [7192573,3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree669=true := by decide +kernel
private theorem branch669 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes669 _ tree669 _ _ _ st check669
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree675 : Tree := (.move 14385147 (.split 16777183 (.move 33554367 .stop) .stop))
private def holes675 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check675 : test f holes675 [3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree675=true := by decide +kernel
private theorem branch675 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes675 _ tree675 _ _ _ st check675
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree680 : Tree := (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 (.move 16777085 .stop)))
private def holes680 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check680 : test f holes680 [602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree680=true := by decide +kernel
private theorem branch680 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes680 _ tree680 _ _ _ st check680
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree707 : Tree := (.split 2147483647 (.move 4294967295 (.move 8589934589 .stop)) (.move 4294967295 .stop))
private def holes707 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check707 : test f holes707 [2147477503,1272971263,260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147477504 tree707=true := by decide +kernel
private theorem branch707 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2147477503,1272971263,260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147477504) : False := by
  apply sound C f holes707 _ tree707 _ _ _ st check707
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree713 : Tree := (.split 2147483647 (.move 4294967295 (.move 8589934589 .stop)) (.move 4294967295 .stop))
private def holes713 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check713 : test f holes713 [1272971263,260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2147477503,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147477504 tree713=true := by decide +kernel
private theorem branch713 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1272971263,260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2147477503,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147477504) : False := by
  apply sound C f holes713 _ tree713 _ _ _ st check713
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree720 : Tree := (.split 2147483647 (.split 2545923103 (.move 5091846207 .stop) (.move 5091846207 .stop)) (.split 2545923103 (.move 5091846207 .stop) (.move 5091846207 .stop)))
private def holes720 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check720 : test f holes720 [2147477503,260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147477504 tree720=true := by decide +kernel
private theorem branch720 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2147477503,260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147477504) : False := by
  apply sound C f holes720 _ tree720 _ _ _ st check720
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree731 : Tree := (.split 2147483647 (.split 2545923103 (.move 5091846207 .stop) (.move 5091846207 .stop)) (.split 2545923103 (.move 5091846207 .stop) (.move 5091846207 .stop)))
private def holes731 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check731 : test f holes731 [260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2147477503,1272971263,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147477504 tree731=true := by decide +kernel
private theorem branch731 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2147477503,1272971263,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2147477504) : False := by
  apply sound C f holes731 _ tree731 _ _ _ st check731
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree745 : Tree := (.split 2147477503 (.split 2147483647 (.move 4294967295 .stop) (.move 4294967295 .stop)) (.split 2147483647 (.move 4294967295 .stop) (.move 4294967295 .stop)))
private def holes745 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check745 : test f holes745 [1272971263,520029463,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [260046847,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264 tree745=true := by decide +kernel
private theorem branch745 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1272971263,520029463,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [260046847,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264) : False := by
  apply sound C f holes745 _ tree745 _ _ _ st check745
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree756 : Tree := (.split 2147477503 (.split 2147483647 (.split 2545923103 .stop (.move 5091846207 .stop)) (.split 2545923103 .stop .stop)) .stop)
private def holes756 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check756 : test f holes756 [520029463,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,260046847,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264 tree756=true := by decide +kernel
private theorem branch756 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [520029463,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,260046847,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264) : False := by
  apply sound C f holes756 _ tree756 _ _ _ st check756
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree766 : Tree := (.move 1040058927 (.split 1272971263 (.split 2147477503 .stop .stop) (.split 2147477503 .stop .stop)))
private def holes766 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check766 : test f holes766 [57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [520029463,260046847,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 520029464 tree766=true := by decide +kernel
private theorem branch766 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [520029463,260046847,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 520029464) : False := by
  apply sound C f holes766 _ tree766 _ _ _ st check766
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree781 : Tree := (.split 2147477503 (.split 2147483647 (.move 4294967295 (.move 8589934589 .stop)) (.move 4294967295 .stop)) (.split 2147483647 (.move 4294967295 .stop) (.move 4294967295 .stop)))
private def holes781 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check781 : test f holes781 [1272971263,536866807,260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264 tree781=true := by decide +kernel
private theorem branch781 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1272971263,536866807,260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264) : False := by
  apply sound C f holes781 _ tree781 _ _ _ st check781
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree793 : Tree := (.split 2147477503 (.split 2147483647 (.move 4294967295 .stop) (.move 4294967295 .stop)) (.split 2147483647 (.move 4294967295 .stop) (.move 4294967295 .stop)))
private def holes793 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check793 : test f holes793 [536866807,260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264 tree793=true := by decide +kernel
private theorem branch793 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [536866807,260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264) : False := by
  apply sound C f holes793 _ tree793 _ _ _ st check793
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree806 : Tree := (.split 2147477503 (.split 2147483647 (.move 4294967295 .stop) (.move 4294967295 .stop)) (.split 2147483647 (.move 4294967295 .stop) (.move 4294967295 .stop)))
private def holes806 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check806 : test f holes806 [1272971263,260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [536866807,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264 tree806=true := by decide +kernel
private theorem branch806 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1272971263,260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [536866807,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264) : False := by
  apply sound C f holes806 _ tree806 _ _ _ st check806
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree817 : Tree := (.split 2147477503 (.split 2147483647 (.move 4294967295 .stop) (.move 4294967295 .stop)) .stop)
private def holes817 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check817 : test f holes817 [260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,536866807,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264 tree817=true := by decide +kernel
private theorem branch817 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1272971263,536866807,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1272971264) : False := by
  apply sound C f holes817 _ tree817 _ _ _ st check817
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree827 : Tree := (.split 1272971263 (.split 2147477503 (.split 2147483647 (.move 4294967295 .stop) (.move 4294967295 .stop)) .stop) (.split 2147477503 .stop .stop))
private def holes827 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check827 : test f holes827 [536866807,520029463,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1073733615 tree827=true := by decide +kernel
private theorem branch827 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [536866807,520029463,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1073733615) : False := by
  apply sound C f holes827 _ tree827 _ _ _ st check827
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree838 : Tree := (.move 1073733615 (.split 1272971263 (.split 2147477503 .stop .stop) (.split 2147477503 .stop .stop)))
private def holes838 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check838 : test f holes838 [520029463,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [536866807,260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 536866808 tree838=true := by decide +kernel
private theorem branch838 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [520029463,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [536866807,260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 536866808) : False := by
  apply sound C f holes838 _ tree838 _ _ _ st check838
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree847 : Tree := (.move 1073733615 (.split 1272971263 (.split 1783758103 .stop (.split 2147477503 .stop .stop)) (.split 1783758103 .stop .stop)))
private def holes847 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check847 : test f holes847 [536866807,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [520029463,260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 536866808 tree847=true := by decide +kernel
private theorem branch847 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [536866807,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [520029463,260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 536866808) : False := by
  apply sound C f holes847 _ tree847 _ _ _ st check847
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree857 : Tree := (.move 1073733615 (.split 1272971263 (.split 1783758103 .stop .stop) (.split 1783758103 .stop .stop)))
private def holes857 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check857 : test f holes857 [67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [536866807,520029463,260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 536866808 tree857=true := by decide +kernel
private theorem branch857 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [536866807,520029463,260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 536866808) : False := by
  apply sound C f holes857 _ tree857 _ _ _ st check857
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree866 : Tree := (.split 260046847 (.move 520093695 (.move 1040187389 .stop)) (.split 520029463 (.move 1040058927 .stop) (.move 1040058927 .stop)))
private def holes866 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check866 : test f holes866 [7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [67108351,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 134216703 tree866=true := by decide +kernel
private theorem branch866 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [67108351,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 134216703) : False := by
  apply sound C f holes866 _ tree866 _ _ _ st check866
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree876 : Tree := (.split 16252801 .stop (.move 32505603 (.move 65011205 (.move 130022409 (.move 260044817 (.move 520089633 .stop))))))
private def holes876 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check876 : test f holes876 [8126401,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402 tree876=true := by decide +kernel
private theorem branch876 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126401,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402) : False := by
  apply sound C f holes876 _ tree876 _ _ _ st check876
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree884 : Tree := (.move 16252803 (.move 32505605 (.move 65011209 (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop)))))
private def holes884 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check884 : test f holes884 [3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126401,7192573,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402 tree884=true := by decide +kernel
private theorem branch884 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126401,7192573,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402) : False := by
  apply sound C f holes884 _ tree884 _ _ _ st check884
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree896 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 .stop)) (.move 67108335 (.move 134216669 .stop)))
private def holes896 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check896 : test f holes896 [27871231,4194271,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 27871232 tree896=true := by decide +kernel
private theorem branch896 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [27871231,4194271,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 27871232) : False := by
  apply sound C f holes896 _ tree896 _ _ _ st check896
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree903 : Tree := (.split 33554167 (.split 66085303 (.move 132170607 .stop) (.move 132170607 .stop)) (.split 66085303 .stop (.move 132170607 .stop)))
private def holes903 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check903 : test f holes903 [4194271,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [27871231,3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 27871232 tree903=true := by decide +kernel
private theorem branch903 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [27871231,3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 27871232) : False := by
  apply sound C f holes903 _ tree903 _ _ _ st check903
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree914 : Tree := (.split 16252801 (.move 32505603 (.move 65011205 .stop)) (.move 32505603 (.move 65011205 .stop)))
private def holes914 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check914 : test f holes914 [8126401,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402 tree914=true := by decide +kernel
private theorem branch914 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126401,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402) : False := by
  apply sound C f holes914 _ tree914 _ _ _ st check914
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree921 : Tree := (.move 16252803 (.split 27871231 (.move 55742463 .stop) (.move 55742463 .stop)))
private def holes921 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check921 : test f holes921 [2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126401,4194271,3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402 tree921=true := by decide +kernel
private theorem branch921 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126401,4194271,3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402) : False := by
  apply sound C f holes921 _ tree921 _ _ _ st check921
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree933 : Tree := (.split 57540583 (.split 65003713 (.move 130007427 .stop) (.move 130007427 .stop)) (.split 65003713 .stop (.move 130007427 .stop)))
private def holes933 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check933 : test f holes933 [33554167,7192573,4194271,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree933=true := by decide +kernel
private theorem branch933 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,7192573,4194271,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes933 _ tree933 _ _ _ st check933
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree943 : Tree := (.split 57540583 (.split 65003713 .stop .stop) (.split 65003713 .stop .stop))
private def holes943 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check943 : test f holes943 [7192573,4194271,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168 tree943=true := by decide +kernel
private theorem branch943 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,4194271,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [33554167,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes943 _ tree943 _ _ _ st check943
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree950 : Tree := (.move 14385147 (.move 28770293 (.split 33554167 (.split 65003713 .stop .stop) (.split 65003713 .stop .stop))))
private def holes950 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check950 : test f holes950 [4194271,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree950=true := by decide +kernel
private theorem branch950 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes950 _ tree950 _ _ _ st check950
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree961 : Tree := (.split 16252801 (.move 32505603 (.split 57540583 .stop .stop)) (.move 32505603 (.split 57540583 .stop .stop)))
private def holes961 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check961 : test f holes961 [8126401,7192573,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402 tree961=true := by decide +kernel
private theorem branch961 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126401,7192573,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402) : False := by
  apply sound C f holes961 _ tree961 _ _ _ st check961
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree970 : Tree := (.move 16252803 (.move 32505605 .stop))
private def holes970 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check970 : test f holes970 [7192573,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126401,4194271,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402 tree970=true := by decide +kernel
private theorem branch970 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126401,4194271,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402) : False := by
  apply sound C f holes970 _ tree970 _ _ _ st check970
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree973 : Tree := (.split 8126401 (.split 16252801 (.move 32505603 .stop) (.move 32505603 .stop)) (.move 16252803 (.move 32505605 .stop)))
private def holes973 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check973 : test f holes973 [3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree973=true := by decide +kernel
private theorem branch973 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes973 _ tree973 _ _ _ st check973
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree983 : Tree := (.move 8388543 (.move 16777085 (.split 27871231 .stop .stop)))
private def holes983 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check983 : test f holes983 [4194271,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272 tree983=true := by decide +kernel
private theorem branch983 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes983 _ tree983 _ _ _ st check983
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree988 : Tree := (.split 8126401 (.split 16252801 (.move 32505603 .stop) (.move 32505603 .stop)) (.move 16252803 (.split 27871231 .stop .stop)))
private def holes988 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check988 : test f holes988 [1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,3596287,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272 tree988=true := by decide +kernel
private theorem branch988 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,3596287,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes988 _ tree988 _ _ _ st check988
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1002 : Tree := (.move 14385147 (.split 16777183 (.split 33554167 .stop .stop) (.split 32505793 .stop .stop)))
private def holes1002 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1002 : test f holes1002 [7192573,4194271,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1002=true := by decide +kernel
private theorem branch1002 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,4194271,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1002 _ tree1002 _ _ _ st check1002
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1010 : Tree := (.move 14385147 (.split 16777183 (.split 33554167 .stop .stop) (.split 32505793 .stop .stop)))
private def holes1010 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1010 : test f holes1010 [4194271,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1010=true := by decide +kernel
private theorem branch1010 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1010 _ tree1010 _ _ _ st check1010
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1020 : Tree := (.split 16252801 (.split 16777183 (.move 33554367 .stop) (.move 33554367 .stop)) (.split 16777183 (.move 33554367 .stop) .stop))
private def holes1020 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1020 : test f holes1020 [8126401,7192573,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402 tree1020=true := by decide +kernel
private theorem branch1020 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126401,7192573,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402) : False := by
  apply sound C f holes1020 _ tree1020 _ _ _ st check1020
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1030 : Tree := (.move 16252803 (.split 16777183 (.move 33554367 .stop) .stop))
private def holes1030 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1030 : test f holes1030 [7192573,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126401,4194271,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402 tree1030=true := by decide +kernel
private theorem branch1030 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [8126401,4194271,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126402) : False := by
  apply sound C f holes1030 _ tree1030 _ _ _ st check1030
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1035 : Tree := (.split 8126401 (.split 16252801 .stop .stop) (.move 16252803 .stop))
private def holes1035 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1035 : test f holes1035 [3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1035=true := by decide +kernel
private theorem branch1035 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1035 _ tree1035 _ _ _ st check1035
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1042 : Tree := (.move 8388543 (.move 16777085 .stop))
private def holes1042 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1042 : test f holes1042 [4194271,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272 tree1042=true := by decide +kernel
private theorem branch1042 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes1042 _ tree1042 _ _ _ st check1042
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1045 : Tree := (.split 8126401 (.split 16252801 .stop .stop) (.move 16252803 .stop))
private def holes1045 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1045 : test f holes1045 [2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,3596287,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272 tree1045=true := by decide +kernel
private theorem branch1045 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,3596287,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes1045 _ tree1045 _ _ _ st check1045
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1053 : Tree := (.split 7192573 (.move 14385147 .stop) (.move 14385147 .stop))
private def holes1053 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1053 : test f holes1053 [4194271,3596287,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272 tree1053=true := by decide +kernel
private theorem branch1053 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,3596287,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes1053 _ tree1053 _ _ _ st check1053
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1059 : Tree := (.split 8126401 (.split 16252801 .stop .stop) (.move 16252803 .stop))
private def holes1059 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1059 : test f holes1059 [7192573,3596287,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1059=true := by decide +kernel
private theorem branch1059 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1059 _ tree1059 _ _ _ st check1059
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1065 : Tree := (.split 8126401 (.split 16252801 .stop .stop) (.move 16252803 .stop))
private def holes1065 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1065 : test f holes1065 [3596287,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1065=true := by decide +kernel
private theorem branch1065 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1065 _ tree1065 _ _ _ st check1065
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1071 : Tree := (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.split 8126401 .stop (.move 16252803 .stop)))
private def holes1071 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1071 : test f holes1071 [1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1071=true := by decide +kernel
private theorem branch1071 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1071 _ tree1071 _ _ _ st check1071
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1084 : Tree := (.split 9943873 (.move 19887747 .stop) (.move 19887747 .stop))
private def holes1084 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1084 : test f holes1084 [7192573,4194271,3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1084=true := by decide +kernel
private theorem branch1084 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,4194271,3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1084 _ tree1084 _ _ _ st check1084
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1089 : Tree := (.split 9943873 (.move 19887747 .stop) (.move 19887747 .stop))
private def holes1089 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1089 : test f holes1089 [4194271,3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1089=true := by decide +kernel
private theorem branch1089 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1089 _ tree1089 _ _ _ st check1089
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1095 : Tree := (.split 8126401 (.split 9943873 .stop (.split 16252801 .stop .stop)) (.split 9943873 (.move 19887747 .stop) (.move 19887747 .stop)))
private def holes1095 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1095 : test f holes1095 [7192573,3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1095=true := by decide +kernel
private theorem branch1095 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1095 _ tree1095 _ _ _ st check1095
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1106 : Tree := (.split 8126401 (.split 9943873 .stop .stop) (.split 9943873 .stop (.move 19887747 .stop)))
private def holes1106 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1106 : test f holes1106 [3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1106=true := by decide +kernel
private theorem branch1106 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,4194271,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1106 _ tree1106 _ _ _ st check1106
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1115 : Tree := (.move 8388543 (.split 9943873 .stop .stop))
private def holes1115 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1115 : test f holes1115 [4194271,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272 tree1115=true := by decide +kernel
private theorem branch1115 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes1115 _ tree1115 _ _ _ st check1115
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1119 : Tree := (.split 8126401 .stop (.split 9943873 .stop .stop))
private def holes1119 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1119 : test f holes1119 [1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,3596287,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272 tree1119=true := by decide +kernel
private theorem branch1119 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [4194271,3596287,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes1119 _ tree1119 _ _ _ st check1119
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1126 : Tree := (.split 4194271 (.split 7192573 (.split 9943873 .stop .stop) .stop) (.split 7192573 .stop .stop))
private def holes1126 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1126 : test f holes1126 [3596287,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1126=true := by decide +kernel
private theorem branch1126 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1126 _ tree1126 _ _ _ st check1126
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1135 : Tree := (.split 4194271 (.move 8388543 .stop) (.split 8126401 .stop .stop))
private def holes1135 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1135 : test f holes1135 [524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1135=true := by decide +kernel
private theorem branch1135 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1135 _ tree1135 _ _ _ st check1135
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree612 : Tree := (.split 602143 (.split 1048447 (.split 1048573 .stop (.split 2096893 .stop (.split 3596287 .stop (.hole 0)))) (.split 1048573 (.move 2097147 (.hole 1)) (.move 2097147 (.split 3596287 (.split 4194271 (.split 7192573 (.hole 2) (.hole 3)) (.split 7192573 (.hole 4) (.hole 5))) (.hole 6))))) (.split 1048447 (.split 1048573 (.split 2096893 (.split 3596287 (.split 4194271 .stop (.split 7192573 (.split 8126401 .stop (.move 16252803 (.move 32505605 (.split 57540583 (.split 67108351 .stop (.move 134216703 (.split 260046847 (.move 520093695 (.move 1040187389 (.split 1272971263 (.split 2147477503 (.hole 7) (.hole 8)) (.split 2147477503 (.hole 9) (.hole 10))))) (.split 520029463 (.move 1040058927 (.split 1272971263 (.hole 11) (.hole 12))) (.hole 13))))) (.split 67108351 (.move 134216703 (.split 260046847 (.move 520093695 (.split 536866807 (.move 1073733615 (.split 1272971263 (.hole 14) (.hole 15))) (.move 1073733615 (.split 1272971263 (.hole 16) (.hole 17))))) (.split 520029463 (.split 536866807 (.move 1073733615 (.hole 18)) (.hole 19)) (.split 536866807 (.hole 20) (.hole 21))))) (.move 134216703 (.hole 22))))))) (.split 8126401 (.hole 23) (.hole 24)))) (.split 4194271 (.move 8388543 (.move 16777085 (.split 27871231 (.hole 25) (.hole 26)))) (.split 8126401 (.hole 27) (.hole 28)))) (.split 3596287 (.split 4194271 (.split 7192573 (.move 14385147 (.move 28770293 (.split 33554167 (.hole 29) (.hole 30)))) (.hole 31)) (.split 7192573 (.split 8126401 (.hole 32) (.hole 33)) (.hole 34))) (.split 4194271 (.hole 35) (.hole 36)))) (.split 2096893 (.split 3596287 (.split 4194271 (.split 7192573 (.hole 37) (.hole 38)) (.split 7192573 (.split 8126401 (.hole 39) (.hole 40)) (.hole 41))) (.split 4194271 (.hole 42) (.hole 43))) (.split 3596287 (.split 4194271 (.hole 44) (.split 7192573 (.hole 45) (.hole 46))) (.hole 47)))) (.split 1048573 (.move 2097147 (.split 3596287 (.split 4194271 (.split 7192573 (.hole 48) (.hole 49)) (.split 7192573 (.hole 50) (.hole 51))) (.split 4194271 (.hole 52) (.hole 53)))) (.move 2097147 (.split 3596287 (.hole 54) (.hole 55))))))
private def holes612 : List (List ℕ × List ℕ × ℕ) := [([1048447,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,2096893,1048573,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([1048573,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2097147),([7192573,4194271,3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([4194271,3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([7192573,3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([3596287,602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,4194271,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([602143,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,1048573,1048447,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([2147477503,1272971263,260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2147477504),([1272971263,260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[2147477503,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2147477504),([2147477503,260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1272971263,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2147477504),([260046847,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[2147477503,1272971263,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2147477504),([1272971263,520029463,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[260046847,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1272971264),([520029463,57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1272971263,260046847,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1272971264),([57540583,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[520029463,260046847,67108351,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],520029464),([1272971263,536866807,260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1272971264),([536866807,260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1272971263,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1272971264),([1272971263,260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[536866807,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1272971264),([260046847,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1272971263,536866807,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1272971264),([536866807,520029463,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1073733615),([520029463,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[536866807,260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],536866808),([536866807,67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[520029463,260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],536866808),([67108351,7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[536866807,520029463,260046847,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],536866808),([7192573,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[67108351,57540583,8126401,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],134216703),([8126401,3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126402),([3596287,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[8126401,7192573,4194271,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126402),([27871231,4194271,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],27871232),([4194271,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[27871231,3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],27871232),([8126401,2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126402),([2096893,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[8126401,4194271,3596287,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126402),([33554167,7192573,4194271,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([7192573,4194271,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[33554167,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554168),([4194271,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([8126401,7192573,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126402),([7192573,3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[8126401,4194271,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126402),([3596287,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,4194271,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([4194271,1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],4194272),([1048573,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,3596287,2096893,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],4194272),([7192573,4194271,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([4194271,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([8126401,7192573,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126402),([7192573,3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[8126401,4194271,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126402),([3596287,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,4194271,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([4194271,2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],4194272),([2096893,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,3596287,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],4194272),([4194271,3596287,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],4194272),([7192573,3596287,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([3596287,1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,4194271,2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([1048447,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,2096893,1048573,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([7192573,4194271,3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([4194271,3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([7192573,3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([3596287,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,4194271,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([4194271,1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],4194272),([1048573,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[4194271,3596287,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],4194272),([3596287,524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[1048573,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,1048573,1048447,602143,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check612 : test f holes612 [524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 524288 tree612=true := by decide +kernel
private theorem branch612 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313] [262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 524288) : False := by
  apply sound C f holes612 _ tree612 _ _ _ st check612
  intro z hz
  simp only [holes612,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch620 C
  · exact branch639 C
  · exact branch652 C
  · exact branch660 C
  · exact branch669 C
  · exact branch675 C
  · exact branch680 C
  · exact branch707 C
  · exact branch713 C
  · exact branch720 C
  · exact branch731 C
  · exact branch745 C
  · exact branch756 C
  · exact branch766 C
  · exact branch781 C
  · exact branch793 C
  · exact branch806 C
  · exact branch817 C
  · exact branch827 C
  · exact branch838 C
  · exact branch847 C
  · exact branch857 C
  · exact branch866 C
  · exact branch876 C
  · exact branch884 C
  · exact branch896 C
  · exact branch903 C
  · exact branch914 C
  · exact branch921 C
  · exact branch933 C
  · exact branch943 C
  · exact branch950 C
  · exact branch961 C
  · exact branch970 C
  · exact branch973 C
  · exact branch983 C
  · exact branch988 C
  · exact branch1002 C
  · exact branch1010 C
  · exact branch1020 C
  · exact branch1030 C
  · exact branch1035 C
  · exact branch1042 C
  · exact branch1045 C
  · exact branch1053 C
  · exact branch1059 C
  · exact branch1065 C
  · exact branch1071 C
  · exact branch1084 C
  · exact branch1089 C
  · exact branch1095 C
  · exact branch1106 C
  · exact branch1115 C
  · exact branch1119 C
  · exact branch1126 C
  · exact branch1135 C
private def tree1141 : Tree := (.split 602143 (.split 1048447 (.split 2096893 (.split 3596287 (.split 4194271 (.split 7192573 (.move 14385147 .stop) (.move 14385147 .stop)) (.split 7192573 (.move 14385147 .stop) (.move 14385147 .stop))) (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 .stop))) (.split 3596287 (.split 4194271 (.split 7192573 (.move 14385147 .stop) (.move 14385147 .stop)) (.split 7192573 .stop .stop)) (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)))) (.move 2096895 (.split 3596287 (.split 4194271 (.split 7192573 .stop .stop) (.split 7192573 .stop .stop)) (.split 4194271 (.move 8388543 .stop) .stop)))) (.split 1048447 (.split 2096893 (.split 3596287 (.split 4194271 (.split 7192573 .stop .stop) (.split 7192573 .stop .stop)) (.split 4194271 (.move 8388543 .stop) (.split 8126401 .stop .stop))) (.split 3596287 (.split 4194271 (.split 7192573 .stop .stop) .stop) (.split 4194271 .stop .stop))) (.move 2096895 (.split 3596287 .stop .stop))))
private def holes1141 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1141 : test f holes1141 [131071,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 524288 tree1141=true := by decide +kernel
private theorem branch1141 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [131071,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 524288) : False := by
  apply sound C f holes1141 _ tree1141 _ _ _ st check1141
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1229 : Tree := (.move 14385147 (.move 28770293 (.split 57540583 .stop .stop)))
private def holes1229 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1229 : test f holes1229 [7192573,3596287,524221,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1229=true := by decide +kernel
private theorem branch1229 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,524221,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1229 _ tree1229 _ _ _ st check1229
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1234 : Tree := (.move 14385147 (.move 28770293 .stop))
private def holes1234 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1234 : test f holes1234 [3596287,524221,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,524287,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1234=true := by decide +kernel
private theorem branch1234 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,524221,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,524287,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1234 _ tree1234 _ _ _ st check1234
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1237 : Tree := (.move 7192575 (.move 14385149 (.move 28770297 .stop)))
private def holes1237 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1237 : test f holes1237 [524221,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,524287,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1237=true := by decide +kernel
private theorem branch1237 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524221,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,524287,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1237 _ tree1237 _ _ _ st check1237
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1249 : Tree := (.move 33554367 (.split 57540583 (.move 115081167 .stop) .stop))
private def holes1249 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1249 : test f holes1249 [16777183,7192573,3596287,524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184 tree1249=true := by decide +kernel
private theorem branch1249 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,7192573,3596287,524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes1249 _ tree1249 _ _ _ st check1249
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1254 : Tree := (.move 33554367 (.split 57540583 .stop .stop))
private def holes1254 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1254 : test f holes1254 [7192573,3596287,524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184 tree1254=true := by decide +kernel
private theorem branch1254 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes1254 _ tree1254 _ _ _ st check1254
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1259 : Tree := (.split 16777183 (.move 33554367 (.move 67108733 .stop)) (.move 33554367 .stop))
private def holes1259 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1259 : test f holes1259 [3596287,524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 14385147 tree1259=true := by decide +kernel
private theorem branch1259 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 14385147) : False := by
  apply sound C f holes1259 _ tree1259 _ _ _ st check1259
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1267 : Tree := (.split 16777183 (.move 33554367 .stop) (.move 33554367 .stop))
private def holes1267 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1267 : test f holes1267 [524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 14385149 tree1267=true := by decide +kernel
private theorem branch1267 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 14385149) : False := by
  apply sound C f holes1267 _ tree1267 _ _ _ st check1267
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1274 : Tree := (.split 3596287 (.split 7192573 .stop .stop) (.move 7192575 .stop))
private def holes1274 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1274 : test f holes1274 [507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2097149 tree1274=true := by decide +kernel
private theorem branch1274 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2097149) : False := by
  apply sound C f holes1274 _ tree1274 _ _ _ st check1274
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1291 : Tree := (.split 57540583 (.move 115081167 (.move 230162333 .stop)) (.move 115081167 .stop))
private def holes1291 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1291 : test f holes1291 [16777183,16252861,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554367 tree1291=true := by decide +kernel
private theorem branch1291 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,16252861,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554367) : False := by
  apply sound C f holes1291 _ tree1291 _ _ _ st check1291
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1298 : Tree := (.split 57540583 (.move 115081167 .stop) (.move 115081167 .stop))
private def holes1298 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1298 : test f holes1298 [16252861,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554367 tree1298=true := by decide +kernel
private theorem branch1298 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16252861,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554367) : False := by
  apply sound C f holes1298 _ tree1298 _ _ _ st check1298
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1306 : Tree := (.split 65011447 (.move 130022895 .stop) (.move 130022895 .stop))
private def holes1306 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1306 : test f holes1306 [57540583,16777183,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584 tree1306=true := by decide +kernel
private theorem branch1306 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [57540583,16777183,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584) : False := by
  apply sound C f holes1306 _ tree1306 _ _ _ st check1306
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1311 : Tree := (.split 65011447 (.move 130022895 .stop) (.move 130022895 .stop))
private def holes1311 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1311 : test f holes1311 [16777183,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,16252861,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584 tree1311=true := by decide +kernel
private theorem branch1311 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [57540583,16252861,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 57540584) : False := by
  apply sound C f holes1311 _ tree1311 _ _ _ st check1311
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1317 : Tree := (.split 57540583 (.split 65011447 .stop .stop) .stop)
private def holes1317 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1317 : test f holes1317 [8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,16252861,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554367 tree1317=true := by decide +kernel
private theorem branch1317 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,16252861,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 33554367) : False := by
  apply sound C f holes1317 _ tree1317 _ _ _ st check1317
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1325 : Tree := (.split 57540583 .stop .stop)
private def holes1325 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1325 : test f holes1325 [32505727,16777183,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728 tree1325=true := by decide +kernel
private theorem branch1325 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [32505727,16777183,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728) : False := by
  apply sound C f holes1325 _ tree1325 _ _ _ st check1325
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1328 : Tree := (.split 57540583 .stop .stop)
private def holes1328 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1328 : test f holes1328 [16777183,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [32505727,8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728 tree1328=true := by decide +kernel
private theorem branch1328 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [32505727,8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728) : False := by
  apply sound C f holes1328 _ tree1328 _ _ _ st check1328
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1332 : Tree := (.split 57540583 .stop .stop)
private def holes1332 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1332 : test f holes1332 [32505727,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728 tree1332=true := by decide +kernel
private theorem branch1332 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [32505727,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728) : False := by
  apply sound C f holes1332 _ tree1332 _ _ _ st check1332
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1335 : Tree := (.split 57540583 .stop .stop)
private def holes1335 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1335 : test f holes1335 [7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [32505727,16777183,8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728 tree1335=true := by decide +kernel
private theorem branch1335 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [32505727,16777183,8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 32505728) : False := by
  apply sound C f holes1335 _ tree1335 _ _ _ st check1335
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1341 : Tree := (.move 33554367 (.move 67108733 .stop))
private def holes1341 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1341 : test f holes1341 [16777183,16252861,8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184 tree1341=true := by decide +kernel
private theorem branch1341 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,16252861,8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes1341 _ tree1341 _ _ _ st check1341
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1344 : Tree := (.move 33554367 (.move 67108733 .stop))
private def holes1344 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1344 : test f holes1344 [16252861,8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184 tree1344=true := by decide +kernel
private theorem branch1344 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16252861,8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes1344 _ tree1344 _ _ _ st check1344
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1348 : Tree := (.move 33554367 (.split 65011447 .stop .stop))
private def holes1348 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1348 : test f holes1348 [16777183,8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184 tree1348=true := by decide +kernel
private theorem branch1348 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes1348 _ tree1348 _ _ _ st check1348
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1352 : Tree := (.move 33554367 (.split 65011447 .stop .stop))
private def holes1352 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1352 : test f holes1352 [8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,16252861,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184 tree1352=true := by decide +kernel
private theorem branch1352 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,16252861,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes1352 _ tree1352 _ _ _ st check1352
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1358 : Tree := (.split 32505727 (.move 65011455 .stop) .stop)
private def holes1358 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1358 : test f holes1358 [16777183,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184 tree1358=true := by decide +kernel
private theorem branch1358 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes1358 _ tree1358 _ _ _ st check1358
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1362 : Tree := (.split 32505727 .stop .stop)
private def holes1362 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1362 : test f holes1362 [3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,8126431,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184 tree1362=true := by decide +kernel
private theorem branch1362 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,8126431,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes1362 _ tree1362 _ _ _ st check1362
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1368 : Tree := (.split 16777183 (.move 33554367 .stop) (.move 33554367 .stop))
private def holes1368 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1368 : test f holes1368 [16252861,8126431,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862 tree1368=true := by decide +kernel
private theorem branch1368 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16252861,8126431,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862) : False := by
  apply sound C f holes1368 _ tree1368 _ _ _ st check1368
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1373 : Tree := (.split 16777183 (.move 33554367 .stop) (.move 33554367 .stop))
private def holes1373 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1373 : test f holes1373 [8126431,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862 tree1373=true := by decide +kernel
private theorem branch1373 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126431,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16252861,3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16252862) : False := by
  apply sound C f holes1373 _ tree1373 _ _ _ st check1373
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1380 : Tree := (.split 32505727 .stop .stop)
private def holes1380 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1380 : test f holes1380 [16777183,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184 tree1380=true := by decide +kernel
private theorem branch1380 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes1380 _ tree1380 _ _ _ st check1380
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1383 : Tree := (.split 32505727 .stop .stop)
private def holes1383 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1383 : test f holes1383 [524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,8126431,3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184 tree1383=true := by decide +kernel
private theorem branch1383 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [16777183,8126431,3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes1383 _ tree1383 _ _ _ st check1383
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1389 : Tree := (.split 7192573 .stop .stop)
private def holes1389 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1389 : test f holes1389 [3596287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1389=true := by decide +kernel
private theorem branch1389 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1389 _ tree1389 _ _ _ st check1389
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1392 : Tree := (.move 7192575 .stop)
private def holes1392 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1392 : test f holes1392 [524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,524287,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1392=true := by decide +kernel
private theorem branch1392 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,524287,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1392 _ tree1392 _ _ _ st check1392
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1400 : Tree := (.split 16252861 .stop .stop)
private def holes1400 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1400 : test f holes1400 [8126431,7192573,3596287,1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126432 tree1400=true := by decide +kernel
private theorem branch1400 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126431,7192573,3596287,1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126432) : False := by
  apply sound C f holes1400 _ tree1400 _ _ _ st check1400
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1403 : Tree := (.move 16252863 .stop)
private def holes1403 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1403 : test f holes1403 [7192573,3596287,1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126432 tree1403=true := by decide +kernel
private theorem branch1403 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7192573,3596287,1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [8126431,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8126432) : False := by
  apply sound C f holes1403 _ tree1403 _ _ _ st check1403
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1405 : Tree := (.split 8126431 (.split 16252861 .stop .stop) (.move 16252863 .stop))
private def holes1405 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1405 : test f holes1405 [3596287,1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574 tree1405=true := by decide +kernel
private theorem branch1405 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [7192573,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192574) : False := by
  apply sound C f holes1405 _ tree1405 _ _ _ st check1405
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1412 : Tree := (.split 8126431 (.split 16252861 .stop .stop) .stop)
private def holes1412 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1412 : test f holes1412 [1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192575 tree1412=true := by decide +kernel
private theorem branch1412 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 7192575) : False := by
  apply sound C f holes1412 _ tree1412 _ _ _ st check1412
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1419 : Tree := (.split 7192573 .stop .stop)
private def holes1419 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1419 : test f holes1419 [3596287,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1419=true := by decide +kernel
private theorem branch1419 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1419 _ tree1419 _ _ _ st check1419
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1422 : Tree := (.move 7192575 .stop)
private def holes1422 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1422 : test f holes1422 [524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1422=true := by decide +kernel
private theorem branch1422 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1422 _ tree1422 _ _ _ st check1422
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1425 : Tree := (.move 2097149 (.split 3596287 .stop .stop))
private def holes1425 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1425 : test f holes1425 [262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048575 tree1425=true := by decide +kernel
private theorem branch1425 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048575) : False := by
  apply sound C f holes1425 _ tree1425 _ _ _ st check1425
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1435 : Tree := (.split 7192573 (.move 14385147 .stop) (.move 14385147 .stop))
private def holes1435 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1435 : test f holes1435 [3596287,2096893,1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1435=true := by decide +kernel
private theorem branch1435 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,2096893,1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1435 _ tree1435 _ _ _ st check1435
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1440 : Tree := (.move 7192575 .stop)
private def holes1440 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1440 : test f holes1440 [2096893,1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1440=true := by decide +kernel
private theorem branch1440 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2096893,1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1440 _ tree1440 _ _ _ st check1440
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1443 : Tree := (.split 7192573 .stop .stop)
private def holes1443 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1443 : test f holes1443 [3596287,1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1443=true := by decide +kernel
private theorem branch1443 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1443 _ tree1443 _ _ _ st check1443
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1446 : Tree := (.move 7192575 .stop)
private def holes1446 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1446 : test f holes1446 [1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,2096893,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1446=true := by decide +kernel
private theorem branch1446 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,2096893,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1446 _ tree1446 _ _ _ st check1446
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1450 : Tree := (.split 7192573 .stop .stop)
private def holes1450 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1450 : test f holes1450 [3596287,2096893,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1450=true := by decide +kernel
private theorem branch1450 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,2096893,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1450 _ tree1450 _ _ _ st check1450
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1453 : Tree := (.move 7192575 .stop)
private def holes1453 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1453 : test f holes1453 [2096893,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1453=true := by decide +kernel
private theorem branch1453 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2096893,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1453 _ tree1453 _ _ _ st check1453
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1456 : Tree := (.split 7192573 .stop .stop)
private def holes1456 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1456 : test f holes1456 [3596287,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1456=true := by decide +kernel
private theorem branch1456 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3596287,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1456 _ tree1456 _ _ _ st check1456
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1459 : Tree := (.move 7192575 .stop)
private def holes1459 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1459 : test f holes1459 [1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,2096893,1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288 tree1459=true := by decide +kernel
private theorem branch1459 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [3596287,2096893,1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 3596288) : False := by
  apply sound C f holes1459 _ tree1459 _ _ _ st check1459
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1463 : Tree := (.split 3596287 (.split 7192573 .stop .stop) (.move 7192575 .stop))
private def holes1463 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1463 : test f holes1463 [1048573,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2097147 tree1463=true := by decide +kernel
private theorem branch1463 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048573,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2097147) : False := by
  apply sound C f holes1463 _ tree1463 _ _ _ st check1463
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1469 : Tree := (.move 2097147 (.split 3596287 .stop .stop))
private def holes1469 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1469 : test f holes1469 [524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,1048447,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048574 tree1469=true := by decide +kernel
private theorem branch1469 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,1048447,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048574) : False := by
  apply sound C f holes1469 _ tree1469 _ _ _ st check1469
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1475 : Tree := (.split 3596287 .stop .stop)
private def holes1475 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1475 : test f holes1475 [2096893,1048447,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894 tree1475=true := by decide +kernel
private theorem branch1475 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2096893,1048447,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894) : False := by
  apply sound C f holes1475 _ tree1475 _ _ _ st check1475
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1478 : Tree := (.split 3596287 .stop .stop)
private def holes1478 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1478 : test f holes1478 [1048447,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,524287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894 tree1478=true := by decide +kernel
private theorem branch1478 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048447,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,524287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894) : False := by
  apply sound C f holes1478 _ tree1478 _ _ _ st check1478
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1481 : Tree := (.move 2096895 .stop)
private def holes1481 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1481 : test f holes1481 [507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,524287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048448 tree1481=true := by decide +kernel
private theorem branch1481 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,524287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048448) : False := by
  apply sound C f holes1481 _ tree1481 _ _ _ st check1481
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1487 : Tree := (.split 3596287 (.split 7192573 .stop .stop) .stop)
private def holes1487 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1487 : test f holes1487 [2096893,1048573,1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894 tree1487=true := by decide +kernel
private theorem branch1487 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2096893,1048573,1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894) : False := by
  apply sound C f holes1487 _ tree1487 _ _ _ st check1487
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1492 : Tree := (.split 3596287 .stop .stop)
private def holes1492 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1492 : test f holes1492 [1048573,1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894 tree1492=true := by decide +kernel
private theorem branch1492 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048573,1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894) : False := by
  apply sound C f holes1492 _ tree1492 _ _ _ st check1492
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1496 : Tree := (.split 3596287 .stop .stop)
private def holes1496 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1496 : test f holes1496 [2096893,1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894 tree1496=true := by decide +kernel
private theorem branch1496 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2096893,1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894) : False := by
  apply sound C f holes1496 _ tree1496 _ _ _ st check1496
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1499 : Tree := (.split 3596287 .stop .stop)
private def holes1499 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1499 : test f holes1499 [1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,1048573,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894 tree1499=true := by decide +kernel
private theorem branch1499 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [2096893,1048573,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 2096894) : False := by
  apply sound C f holes1499 _ tree1499 _ _ _ st check1499
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1503 : Tree := (.move 2097147 (.split 3596287 .stop .stop))
private def holes1503 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1503 : test f holes1503 [1048573,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048574 tree1503=true := by decide +kernel
private theorem branch1503 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048573,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048574) : False := by
  apply sound C f holes1503 _ tree1503 _ _ _ st check1503
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1507 : Tree := (.move 2097147 (.split 3596287 .stop .stop))
private def holes1507 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1507 : test f holes1507 [524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,1048447,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048574 tree1507=true := by decide +kernel
private theorem branch1507 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048573,1048447,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048574) : False := by
  apply sound C f holes1507 _ tree1507 _ _ _ st check1507
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1512 : Tree := (.split 2096893 .stop .stop)
private def holes1512 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1512 : test f holes1512 [1048447,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048448 tree1512=true := by decide +kernel
private theorem branch1512 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048447,253951,8191,607,439,31,19,3,7,11,13,79,157,313] [524287,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048448) : False := by
  apply sound C f holes1512 _ tree1512 _ _ _ st check1512
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1515 : Tree := (.move 2096895 .stop)
private def holes1515 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1515 : test f holes1515 [253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,524287,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048448 tree1515=true := by decide +kernel
private theorem branch1515 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [253951,8191,607,439,31,19,3,7,11,13,79,157,313] [1048447,524287,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 1048448) : False := by
  apply sound C f holes1515 _ tree1515 _ _ _ st check1515
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1220 : Tree := (.split 262111 (.split 507901 (.split 524221 (.split 524287 .stop (.move 1048575 (.move 2097149 (.split 3596287 (.split 7192573 (.hole 0) (.hole 1)) (.hole 2))))) (.split 524287 (.split 1048573 .stop (.move 2097147 (.split 3596287 (.split 7192573 (.move 14385147 (.split 16777183 (.hole 3) (.hole 4))) (.move 14385147 (.hole 5))) (.move 7192575 (.move 14385149 (.hole 6)))))) (.move 1048575 (.move 2097149 (.hole 7))))) (.split 524221 (.split 524287 (.split 1048573 .stop (.move 2097147 (.split 3596287 (.split 7192573 (.split 8126431 (.split 16252861 (.split 16777183 (.move 33554367 (.hole 8)) (.move 33554367 (.hole 9))) (.split 16777183 (.move 33554367 (.split 57540583 (.hole 10) (.hole 11))) (.move 33554367 (.hole 12)))) (.move 16252863 (.split 16777183 (.split 32505727 (.hole 13) (.hole 14)) (.split 32505727 (.hole 15) (.hole 16))))) (.split 8126431 (.split 16252861 (.split 16777183 (.hole 17) (.hole 18)) (.split 16777183 (.hole 19) (.hole 20))) (.move 16252863 (.split 16777183 (.hole 21) (.hole 22))))) (.move 7192575 (.split 8126431 (.split 16252861 (.hole 23) (.hole 24)) (.move 16252863 (.split 16777183 (.hole 25) (.hole 26)))))))) (.move 1048575 (.move 2097149 (.split 3596287 (.hole 27) (.hole 28))))) (.split 524287 (.split 1048573 (.move 2097147 (.split 3596287 (.split 7192573 (.split 8126431 (.hole 29) (.hole 30)) (.hole 31)) (.move 7192575 (.hole 32)))) (.move 2097147 (.split 3596287 (.hole 33) (.hole 34)))) (.move 1048575 (.hole 35))))) (.split 507901 (.split 524287 (.split 1048447 (.split 1048573 (.split 2096893 (.split 3596287 (.hole 36) (.hole 37)) (.split 3596287 (.hole 38) (.hole 39))) (.split 2096893 (.split 3596287 (.hole 40) (.hole 41)) (.split 3596287 (.hole 42) (.hole 43)))) (.split 1048573 (.move 2097147 (.hole 44)) (.hole 45))) (.split 1048447 (.split 2096893 (.hole 46) (.hole 47)) (.hole 48))) (.split 524287 (.split 1048447 (.split 1048573 (.split 2096893 (.hole 49) (.hole 50)) (.split 2096893 (.hole 51) (.hole 52))) (.split 1048573 (.hole 53) (.hole 54))) (.split 1048447 (.hole 55) (.hole 56)))))
private def holes1220 : List (List ℕ × List ℕ × ℕ) := [([7192573,3596287,524221,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[524287,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([3596287,524221,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,524287,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([524221,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,524287,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([16777183,7192573,3596287,524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16777184),([7192573,3596287,524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16777183,1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16777184),([3596287,524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],14385147),([524287,507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,1048573,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],14385149),([507901,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[524287,524221,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2097149),([16777183,16252861,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554367),([16252861,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16777183,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554367),([57540583,16777183,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16252861,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],57540584),([16777183,8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[57540583,16252861,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],57540584),([8126431,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16777183,16252861,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],33554367),([32505727,16777183,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],32505728),([16777183,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[32505727,8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],32505728),([32505727,7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16777183,8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],32505728),([7192573,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[32505727,16777183,8126431,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],32505728),([16777183,16252861,8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16777184),([16252861,8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16777183,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16777184),([16777183,8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16252861,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16777184),([8126431,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16777183,16252861,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16777184),([16777183,3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[8126431,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16777184),([3596287,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16777183,8126431,7192573,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16777184),([16252861,8126431,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16252862),([8126431,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16252861,3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16252862),([16777183,524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[8126431,3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16777184),([524287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[16777183,8126431,3596287,1048573,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],16777184),([3596287,524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[524287,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([524221,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,524287,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([8126431,7192573,3596287,1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126432),([7192573,3596287,1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[8126431,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],8126432),([3596287,1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[7192573,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192574),([1048573,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],7192575),([3596287,524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048573,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([524287,262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,1048573,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([262111,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[524287,524221,507901,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1048575),([3596287,2096893,1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([2096893,1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([3596287,1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[2096893,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([1048573,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,2096893,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([3596287,2096893,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([2096893,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([3596287,1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[2096893,1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([1048447,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[3596287,2096893,1048573,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],3596288),([1048573,524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048447,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2097147),([524287,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048573,1048447,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1048574),([2096893,1048447,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[524287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2096894),([1048447,507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[2096893,524287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2096894),([507901,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048447,524287,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1048448),([2096893,1048573,1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2096894),([1048573,1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[2096893,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2096894),([2096893,1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048573,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2096894),([1048447,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[2096893,1048573,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],2096894),([1048573,524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048447,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1048574),([524287,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048573,1048447,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1048574),([1048447,253951,8191,607,439,31,19,3,7,11,13,79,157,313],[524287,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1048448),([253951,8191,607,439,31,19,3,7,11,13,79,157,313],[1048447,524287,507901,262111,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],1048448)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1220 : test f holes1220 [253951,8191,607,439,31,19,3,7,11,13,79,157,313] [131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 253952 tree1220=true := by decide +kernel
private theorem branch1220 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [253951,8191,607,439,31,19,3,7,11,13,79,157,313] [131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 253952) : False := by
  apply sound C f holes1220 _ tree1220 _ _ _ st check1220
  intro z hz
  simp only [holes1220,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch1229 C
  · exact branch1234 C
  · exact branch1237 C
  · exact branch1249 C
  · exact branch1254 C
  · exact branch1259 C
  · exact branch1267 C
  · exact branch1274 C
  · exact branch1291 C
  · exact branch1298 C
  · exact branch1306 C
  · exact branch1311 C
  · exact branch1317 C
  · exact branch1325 C
  · exact branch1328 C
  · exact branch1332 C
  · exact branch1335 C
  · exact branch1341 C
  · exact branch1344 C
  · exact branch1348 C
  · exact branch1352 C
  · exact branch1358 C
  · exact branch1362 C
  · exact branch1368 C
  · exact branch1373 C
  · exact branch1380 C
  · exact branch1383 C
  · exact branch1389 C
  · exact branch1392 C
  · exact branch1400 C
  · exact branch1403 C
  · exact branch1405 C
  · exact branch1412 C
  · exact branch1419 C
  · exact branch1422 C
  · exact branch1425 C
  · exact branch1435 C
  · exact branch1440 C
  · exact branch1443 C
  · exact branch1446 C
  · exact branch1450 C
  · exact branch1453 C
  · exact branch1456 C
  · exact branch1459 C
  · exact branch1463 C
  · exact branch1469 C
  · exact branch1475 C
  · exact branch1478 C
  · exact branch1481 C
  · exact branch1487 C
  · exact branch1492 C
  · exact branch1496 C
  · exact branch1499 C
  · exact branch1503 C
  · exact branch1507 C
  · exact branch1512 C
  · exact branch1515 C
private def tree1517 : Tree := (.split 262111 (.split 524221 (.split 524287 (.split 602143 (.split 1048573 (.move 2097147 (.split 3596287 (.split 7192573 .stop .stop) (.move 7192575 .stop))) (.move 2097147 (.split 3596287 (.split 7192573 .stop .stop) (.move 7192575 .stop)))) (.split 1048573 (.move 2097147 (.split 3596287 (.split 7192573 .stop .stop) (.move 7192575 .stop))) (.move 2097147 (.split 3596287 .stop .stop)))) (.split 602143 (.move 1204287 (.move 2408573 .stop)) (.move 1204287 (.move 2408573 .stop)))) (.split 524287 (.split 602143 (.split 1048573 (.move 2097147 (.split 3596287 .stop .stop)) (.move 2097147 (.split 3596287 .stop .stop))) (.split 1048573 (.move 2097147 (.split 3596287 .stop .stop)) (.move 2097147 (.split 3596287 .stop .stop)))) (.split 602143 (.move 1204287 (.move 2408573 .stop)) (.move 1204287 (.move 2408573 .stop))))) (.move 524223 (.split 524287 (.split 602143 (.split 1048447 (.split 1048573 (.split 2096893 .stop .stop) (.split 2096893 .stop .stop)) (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop))) (.split 1048447 (.split 1048573 (.split 2096893 .stop .stop) (.split 2096893 .stop .stop)) (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop)))) (.split 602143 (.split 1048447 .stop .stop) (.split 1048447 (.split 2096893 .stop .stop) .stop)))))
private def holes1517 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1517 : test f holes1517 [8191,607,439,31,19,3,7,11,13,79,157,313] [253951,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 253952 tree1517=true := by decide +kernel
private theorem branch1517 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,607,439,31,19,3,7,11,13,79,157,313] [253951,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37] 253952) : False := by
  apply sound C f holes1517 _ tree1517 _ _ _ st check1517
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1620 : Tree := (.move 16383 (.split 19423 (.move 38847 (.split 63487 (.move 126975 (.split 131071 (.split 155383 (.move 310767 .stop) (.move 310767 .stop)) (.split 155383 (.move 310767 .stop) .stop))) (.move 126975 .stop))) (.split 37633 (.move 75267 .stop) (.split 63487 (.move 126975 .stop) (.move 126975 .stop)))))
private def holes1620 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1620 : test f holes1620 [607,439,31,19,3,7,11,13,79,157,313] [8191,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8192 tree1620=true := by decide +kernel
private theorem branch1620 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [607,439,31,19,3,7,11,13,79,157,313] [8191,3967,3511,1213,991,877,379,151,127,109,61,43,37] 8192) : False := by
  apply sound C f holes1620 _ tree1620 _ _ _ st check1620
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1646 : Tree := (.split 991 .stop (.split 1753 (.move 3507 (.split 3967 .stop (.move 7935 (.split 8191 .stop (.move 16383 (.move 32765 (.split 63487 (.move 126975 (.split 131071 (.move 262143 .stop) (.move 262143 .stop))) (.split 75391 (.split 131071 (.move 262143 .stop) (.move 262143 .stop)) (.split 131071 (.split 253951 .stop .stop) (.split 253951 .stop .stop)))))))))) (.move 3507 (.split 3967 (.split 7933 (.split 8191 (.split 16381 (.move 32763 (.split 63463 (.move 126927 (.split 131071 (.split 133303 (.move 266607 .stop) (.move 266607 .stop)) (.split 133303 (.move 266607 .stop) (.move 266607 .stop)))) (.move 126927 (.split 131071 (.split 133303 (.move 266607 .stop) (.move 266607 .stop)) (.split 133303 (.move 266607 .stop) (.move 266607 .stop)))))) (.move 32763 (.split 63463 (.move 126927 .stop) (.move 126927 .stop)))) (.move 16383 (.move 32765 (.split 63463 .stop .stop)))) (.split 8191 (.split 16381 (.move 32763 (.move 65525 .stop)) (.move 32763 (.move 65525 .stop))) (.move 16383 (.move 32765 .stop)))) (.move 7935 (.split 8191 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.move 16383 .stop)))))))
private def holes1646 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1646 : test f holes1646 [877,439,31,19,3,7,11,13,79,157,313] [607,379,151,127,109,61,43,37] 878 tree1646=true := by decide +kernel
private theorem branch1646 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [877,439,31,19,3,7,11,13,79,157,313] [607,379,151,127,109,61,43,37] 878) : False := by
  apply sound C f holes1646 _ tree1646 _ _ _ st check1646
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1739 : Tree := (.split 991 (.move 1983 (.split 3511 (.move 7023 (.split 7927 (.split 8191 (.split 16381 (.split 28087 (.move 56175 (.move 112349 .stop)) (.move 56175 (.move 112349 .stop))) (.split 28087 (.move 56175 (.move 112349 .stop)) (.move 56175 .stop))) (.move 16383 (.split 28087 (.move 56175 .stop) .stop))) (.split 8191 (.split 16381 (.split 28087 (.split 37657 (.move 75315 .stop) (.move 75315 .stop)) (.split 37657 .stop (.move 75315 .stop))) (.split 28087 (.split 37657 .stop .stop) (.split 37657 .stop .stop))) (.move 16383 (.split 28087 .stop .stop))))) (.move 7023 (.split 7927 (.split 8191 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.move 16383 .stop)) (.split 8191 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.move 16383 .stop)))))) (.move 1983 (.split 3511 (.split 3967 (.split 7933 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) .stop)) (.move 7935 .stop)) (.split 3967 (.split 7933 .stop .stop) (.move 7935 .stop)))))
private def holes1739 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1739 : test f holes1739 [439,31,19,3,7,11,13,79,157,313] [877,607,379,151,127,109,61,43,37] 878 tree1739=true := by decide +kernel
private theorem branch1739 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [439,31,19,3,7,11,13,79,157,313] [877,607,379,151,127,109,61,43,37] 878) : False := by
  apply sound C f holes1739 _ tree1739 _ _ _ st check1739
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1830 : Tree := (.split 1213 .stop (.split 1237 .stop (.move 2475 (.move 4949 (.split 4951 (.split 8191 (.split 9901 (.split 16381 (.split 19423 (.split 19801 (.move 39603 (.move 79205 .stop)) (.move 39603 (.move 79205 .stop))) (.split 19801 (.move 39603 (.move 79205 .stop)) (.move 39603 .stop))) (.split 19423 (.split 19801 (.move 39603 (.move 79205 .stop)) (.move 39603 .stop)) (.split 19801 (.move 39603 .stop) (.move 39603 .stop)))) (.split 16381 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)) (.split 19423 (.move 38847 .stop) (.move 38847 .stop)))) (.split 9901 (.split 19423 (.split 19801 (.move 39603 .stop) (.move 39603 .stop)) (.split 19801 (.move 39603 .stop) (.move 39603 .stop))) (.split 19423 .stop .stop))) (.split 8191 (.split 16381 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)) (.split 19423 .stop .stop)) (.move 16383 .stop)))))))
private def holes1830 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1830 : test f holes1830 [619,607,31,19,3,7,11,13,79,157,313] [439,379,151,127,109,61,43,37] 620 tree1830=true := by decide +kernel
private theorem branch1830 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [619,607,31,19,3,7,11,13,79,157,313] [439,379,151,127,109,61,43,37] 620) : False := by
  apply sound C f holes1830 _ tree1830 _ _ _ st check1830
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1909 : Tree := (.split 3517 .stop (.move 7035 (.split 7927 .stop (.split 8191 .stop (.split 14071 .stop (.move 28143 (.move 56285 (.move 112569 (.split 131071 (.move 262143 (.move 524285 (.split 524287 .stop (.split 900607 (.split 1801213 .stop (.split 2029567 .stop (.move 4059135 (.split 4194271 .stop (.move 8388543 (.move 16777085 (.split 28819423 (.move 57638847 (.split 67108351 .stop (.move 134216703 (.split 153866623 .stop (.move 307733247 (.move 615466493 (.split 635961343 (.move 1271922687 (.split 2147483647 (.move 4294967295 (.move 8589934589 (.move 17179869177 (.move 34359738353 .stop)))) (.move 4294967295 (.move 8589934589 (.move 17179869177 .stop))))) (.move 1271922687 (.split 2147483647 (.move 4294967295 (.move 8589934589 .stop)) (.move 4294967295 (.move 8589934589 .stop))))))))))) (.move 57638847 (.split 67108351 (.move 134216703 (.split 153866623 (.move 307733247 (.split 536866807 (.move 1073733615 .stop) (.move 1073733615 .stop))) (.move 307733247 (.split 536866807 (.split 635961343 .stop .stop) .stop)))) (.move 134216703 (.split 153866623 (.move 307733247 (.move 615466493 .stop)) (.move 307733247 (.move 615466493 .stop))))))))))))) (.move 1801215 (.split 2029567 (.move 4059135 (.split 4194271 (.move 8388543 (.move 16777085 (.split 33554167 .stop .stop))) (.move 8388543 (.move 16777085 (.move 33554169 .stop))))) (.split 3486337 (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 (.move 16777085 .stop))) (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 (.move 16777085 .stop)))))))))) (.move 262143 (.move 524285 (.split 524287 (.split 900607 (.split 1048573 (.split 1801213 (.split 2029567 (.move 4059135 .stop) (.move 4059135 .stop)) (.split 2029567 (.move 4059135 .stop) (.move 4059135 .stop))) (.split 1801213 (.split 2029567 (.move 4059135 .stop) (.move 4059135 .stop)) (.split 2029567 (.move 4059135 .stop) (.move 4059135 .stop)))) (.split 1048573 (.split 2029567 (.move 4059135 .stop) .stop) (.split 2029567 .stop .stop))) (.split 900607 (.split 1801213 .stop .stop) (.move 1801215 .stop))))))))))))))
private def holes1909 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1909 : test f holes1909 [1759,1213,991,607,31,19,3,7,11,13,79,157,313] [1279,619,439,379,151,127,109,61,43,37] 1760 tree1909=true := by decide +kernel
private theorem branch1909 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1759,1213,991,607,31,19,3,7,11,13,79,157,313] [1279,619,439,379,151,127,109,61,43,37] 1760) : False := by
  apply sound C f holes1909 _ tree1909 _ _ _ st check1909
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree2058 : Tree := (.move 3519 (.split 5119 (.split 7927 (.split 8191 (.split 16381 (.move 32763 (.move 65525 (.move 131049 (.split 131071 (.move 262143 .stop) (.move 262143 .stop))))) (.move 32763 (.move 65525 (.move 131049 .stop)))) (.move 16383 (.move 32765 (.move 65529 .stop)))) (.split 8191 (.split 16381 (.move 32763 (.move 65525 (.move 131049 .stop))) (.move 32763 (.move 65525 .stop))) (.move 16383 (.move 32765 .stop)))) (.split 7039 (.split 7927 (.split 8191 (.split 16381 (.move 32763 (.split 56311 (.split 112621 (.split 131071 (.split 225241 .stop .stop) .stop) .stop) (.move 112623 .stop))) (.move 32763 (.split 56311 (.split 112621 .stop .stop) (.move 112623 .stop)))) (.move 16383 (.move 32765 .stop))) (.split 8191 (.split 16381 (.move 32763 (.split 56311 .stop .stop)) (.move 32763 (.split 56311 .stop .stop))) (.move 16383 (.move 32765 .stop)))) (.split 7927 (.split 8191 (.split 16381 (.split 20479 (.move 40959 (.move 81917 .stop)) (.move 40959 (.move 81917 .stop))) (.split 20479 (.move 40959 (.move 81917 .stop)) (.move 40959 (.move 81917 .stop)))) (.move 16383 (.split 20479 (.move 40959 .stop) (.move 40959 .stop)))) (.split 8191 (.split 16381 (.split 19819 (.move 39639 .stop) (.split 20479 (.move 40959 .stop) (.move 40959 .stop))) (.split 19819 (.move 39639 .stop) (.split 20479 (.move 40959 .stop) (.move 40959 .stop)))) (.move 16383 (.split 19819 .stop (.split 20479 (.move 40959 .stop) (.move 40959 .stop)))))))))
private def holes2058 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check2058 : test f holes2058 [1213,991,607,31,19,3,7,11,13,79,157,313] [1759,1279,619,439,379,151,127,109,61,43,37] 1760 tree2058=true := by decide +kernel
private theorem branch2058 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1213,991,607,31,19,3,7,11,13,79,157,313] [1759,1279,619,439,379,151,127,109,61,43,37] 1760) : False := by
  apply sound C f holes2058 _ tree2058 _ _ _ st check2058
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree2181 : Tree := (.split 7927 .stop (.split 8191 .stop (.move 16383 (.split 19423 .stop (.move 38847 (.split 40903 (.move 81807 (.split 131071 (.move 262143 (.split 427327 .stop (.split 524287 .stop (.move 1048575 (.split 1799731 (.split 2029567 .stop (.move 4059135 (.split 4194271 (.move 8388543 (.move 16777085 (.split 33554167 (.move 67108335 (.move 134216669 .stop)) (.move 67108335 .stop)))) (.move 8388543 (.move 16777085 (.move 33554169 .stop)))))) (.split 2029567 (.move 4059135 (.split 4194271 (.move 8388543 (.move 16777085 (.split 27348991 (.split 33554167 (.split 64946143 (.move 129892287 .stop) .stop) (.split 64946143 .stop .stop)) (.split 33554167 (.split 64946143 (.move 129892287 .stop) .stop) (.split 64946143 .stop .stop))))) (.move 8388543 (.move 16777085 (.split 27348991 .stop (.move 54697983 .stop)))))) (.move 4059135 (.split 4194271 (.move 8388543 (.move 16777085 (.split 27348991 .stop .stop))) (.move 8388543 (.move 16777085 .stop)))))))))) (.move 262143 (.split 427327 (.split 524287 (.split 1048573 (.split 2029567 (.move 4059135 (.move 8118269 .stop)) (.move 4059135 .stop)) (.split 2029567 (.move 4059135 .stop) (.move 4059135 .stop))) (.move 1048575 (.split 2029567 .stop .stop))) (.split 524287 (.split 1048573 (.split 1799731 (.split 2029567 (.move 4059135 .stop) (.move 4059135 .stop)) (.split 2029567 (.move 4059135 .stop) (.move 4059135 .stop))) (.split 1799731 (.split 2029567 (.move 4059135 .stop) .stop) (.split 2029567 (.move 4059135 .stop) (.move 4059135 .stop)))) (.move 1048575 (.split 1799731 .stop .stop))))))) (.move 81807 (.split 131071 (.move 262143 (.split 427327 (.split 524287 (.split 1048573 .stop .stop) .stop) (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop)))) (.move 262143 (.split 427327 .stop .stop))))))))))
private def holes2181 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check2181 : test f holes2181 [5113,2557,1279,991,607,31,19,3,7,11,13,79,157,313] [1213,619,439,379,151,127,109,61,43,37] 5114 tree2181=true := by decide +kernel
private theorem branch2181 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [5113,2557,1279,991,607,31,19,3,7,11,13,79,157,313] [1213,619,439,379,151,127,109,61,43,37] 5114) : False := by
  apply sound C f holes2181 _ tree2181 _ _ _ st check2181
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree2318 : Tree := (.split 7927 (.split 8191 .stop (.move 16383 (.split 19423 (.move 38847 (.move 77693 (.split 112507 (.split 131071 (.split 155383 (.move 310767 (.split 524287 (.split 1048573 .stop .stop) .stop)) (.move 310767 (.split 524287 .stop .stop))) (.split 155383 (.move 310767 .stop) (.move 310767 .stop))) (.split 131071 (.split 155383 (.move 310767 (.split 524287 .stop .stop)) (.move 310767 (.split 524287 .stop .stop))) (.split 155383 (.move 310767 .stop) (.move 310767 .stop)))))) (.move 38847 (.move 77693 (.split 112507 .stop (.split 131071 (.move 262143 .stop) .stop))))))) (.split 8191 (.split 16381 (.split 19423 .stop (.move 38847 (.move 77693 (.split 112507 (.split 131071 (.move 262143 (.move 524285 .stop)) (.move 262143 (.move 524285 .stop))) (.split 131071 (.move 262143 (.split 427327 .stop .stop)) (.move 262143 (.split 427327 .stop .stop))))))) (.split 19423 (.move 38847 (.move 77693 (.split 112507 (.split 131071 (.split 155383 (.split 262111 (.split 524221 (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop)) .stop) (.move 524223 .stop)) (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop))) (.split 155383 (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop)) (.split 262111 (.split 524221 .stop .stop) .stop))) (.split 131071 (.split 155383 (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop)) (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop))) (.split 155383 (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop)) (.split 262111 (.split 524221 .stop .stop) .stop)))))) (.move 38847 (.move 77693 (.split 112507 (.split 131071 (.split 262111 .stop .stop) .stop) (.split 131071 (.split 262111 .stop .stop) (.split 262111 .stop .stop))))))) (.move 16383 (.split 19423 (.move 38847 (.move 77693 .stop)) (.move 38847 (.move 77693 .stop))))))
private def holes2318 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check2318 : test f holes2318 [2557,1279,991,607,31,19,3,7,11,13,79,157,313] [5113,1213,619,439,379,151,127,109,61,43,37] 5114 tree2318=true := by decide +kernel
private theorem branch2318 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2557,1279,991,607,31,19,3,7,11,13,79,157,313] [5113,1213,619,439,379,151,127,109,61,43,37] 5114) : False := by
  apply sound C f holes2318 _ tree2318 _ _ _ st check2318
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree2473 : Tree := (.move 5115 (.split 7927 (.split 8191 (.split 16381 (.split 19423 (.move 38847 (.split 40927 (.split 81853 .stop .stop) (.move 81855 .stop))) (.move 38847 (.split 40927 (.split 81853 .stop .stop) (.move 81855 .stop)))) (.split 19423 (.move 38847 (.split 40927 (.split 81853 .stop .stop) (.move 81855 .stop))) (.move 38847 .stop))) (.move 16383 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)))) (.split 8191 (.split 16381 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)) (.split 19423 (.move 38847 .stop) (.move 38847 .stop))) (.move 16383 (.split 19423 (.move 38847 .stop) .stop)))))
private def holes2473 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check2473 : test f holes2473 [1279,991,607,31,19,3,7,11,13,79,157,313] [2557,1213,619,439,379,151,127,109,61,43,37] 2558 tree2473=true := by decide +kernel
private theorem branch2473 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1279,991,607,31,19,3,7,11,13,79,157,313] [2557,1213,619,439,379,151,127,109,61,43,37] 2558) : False := by
  apply sound C f holes2473 _ tree2473 _ _ _ st check2473
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree2525 : Tree := (.split 1759 (.split 3517 (.move 7035 (.split 7927 (.split 8191 (.split 16381 (.split 19423 (.move 38847 (.move 77693 .stop)) (.move 38847 (.move 77693 .stop))) (.split 19423 (.move 38847 (.move 77693 .stop)) (.move 38847 (.move 77693 .stop)))) (.move 16383 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)))) (.split 8191 (.split 16381 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)) (.split 19423 (.move 38847 .stop) (.move 38847 .stop))) (.move 16383 (.split 19423 (.move 38847 .stop) .stop))))) (.move 7035 (.split 7927 (.split 8191 (.split 14071 (.split 16381 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)) (.split 19423 (.move 38847 .stop) (.move 38847 .stop))) (.split 16381 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)) (.split 19423 (.move 38847 .stop) (.move 38847 .stop)))) (.split 14071 (.split 19423 .stop .stop) (.split 19423 .stop .stop))) (.split 8191 (.split 14071 (.split 16381 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)) (.split 19423 (.move 38847 .stop) .stop)) (.split 16381 (.split 19423 (.move 38847 .stop) .stop) (.split 19423 .stop .stop))) (.split 14071 .stop .stop))))) (.move 3519 (.split 5119 (.split 7927 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop))) (.split 7039 (.split 7927 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) .stop)) (.split 7927 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)))))))
private def holes2525 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check2525 : test f holes2525 [991,607,31,19,3,7,11,13,79,157,313] [1279,1213,619,439,379,151,127,109,61,43,37] 1280 tree2525=true := by decide +kernel
private theorem branch2525 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [991,607,31,19,3,7,11,13,79,157,313] [1279,1213,619,439,379,151,127,109,61,43,37] 1280) : False := by
  apply sound C f holes2525 _ tree2525 _ _ _ st check2525
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree2672 : Tree := (.split 8191 .stop (.move 16383 (.move 32765 (.split 63463 (.split 112507 (.split 131071 (.move 262143 (.move 524285 (.split 524287 (.split 1048573 .stop (.move 2097147 (.split 4194271 (.move 8388543 (.move 16777085 (.split 16777183 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop)))) (.move 8388543 (.move 16777085 .stop))))) (.move 1048575 (.move 2097149 (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop))))))) (.move 262143 (.move 524285 (.split 524287 (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop)) (.move 1048575 .stop))))) (.split 131071 (.move 262143 (.move 524285 (.split 524287 (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop)) (.move 1048575 (.move 2097149 .stop))))) (.move 262143 (.move 524285 (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop)))))) (.split 112507 (.split 131071 (.move 262143 (.move 524285 (.split 524287 (.split 1015423 .stop .stop) (.split 1015423 .stop .stop)))) (.move 262143 (.move 524285 .stop))) (.split 131071 (.move 262143 (.split 349051 (.split 524287 (.split 1048573 .stop .stop) .stop) (.split 524287 (.split 1015423 .stop .stop) .stop))) (.move 262143 (.split 349051 .stop .stop))))))))
private def holes2672 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check2672 : test f holes2672 [7933,3967,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [5113,991,619,439,379,151,127,109,61,43,37] 7934 tree2672=true := by decide +kernel
private theorem branch2672 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7933,3967,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [5113,991,619,439,379,151,127,109,61,43,37] 7934) : False := by
  apply sound C f holes2672 _ tree2672 _ _ _ st check2672
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree2766 : Tree := (.split 8191 (.split 16381 .stop (.move 32763 (.move 65525 (.split 112507 (.split 126943 (.split 131071 (.split 262111 (.split 524221 (.split 524287 (.split 1048573 (.move 2097147 (.split 4194271 .stop .stop)) (.move 2097147 (.split 4194271 .stop .stop))) (.move 1048575 (.move 2097149 .stop))) (.split 524287 (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop)) (.move 1048575 (.move 2097149 .stop)))) (.move 524223 (.split 524287 (.split 1048447 (.split 1048573 (.split 2096893 .stop .stop) (.split 2096893 .stop .stop)) (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop))) (.split 1048447 .stop .stop)))) (.split 262111 (.split 524221 (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop)) (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop))) (.move 524223 (.split 524287 (.split 1048447 .stop .stop) (.split 1048447 .stop .stop))))) (.split 131071 (.split 262111 (.split 524221 (.split 524287 (.split 1048573 (.split 2031103 .stop .stop) (.split 2031103 .stop .stop)) (.move 1048575 .stop)) (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop))) (.move 524223 (.split 524287 (.split 1048447 .stop .stop) (.split 1048447 .stop .stop)))) (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop)))) (.split 126943 (.split 131071 (.split 262111 (.split 524221 (.split 524287 (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop)) (.move 1048575 .stop)) (.split 524287 (.split 1048573 (.move 2097147 .stop) .stop) (.move 1048575 .stop))) (.move 524223 (.split 524287 (.split 1048447 .stop .stop) (.split 1048447 .stop .stop)))) (.split 262111 (.split 524221 (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop)) .stop) (.move 524223 .stop))) (.split 131071 (.split 262111 (.split 524221 (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop)) (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop))) (.move 524223 .stop)) (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop)))))))) (.move 16383 (.move 32765 (.move 65529 (.split 112507 .stop .stop)))))
private def holes2766 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check2766 : test f holes2766 [3967,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [7933,5113,991,619,439,379,151,127,109,61,43,37] 7934 tree2766=true := by decide +kernel
private theorem branch2766 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3967,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [7933,5113,991,619,439,379,151,127,109,61,43,37] 7934) : False := by
  apply sound C f holes2766 _ tree2766 _ _ _ st check2766
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree2968 : Tree := (.split 33548287 .stop (.split 33554167 .stop (.split 38505463 .stop (.move 77010927 (.move 154021853 (.move 308043705 (.move 616087409 (.split 738197503 (.move 1476395007 .stop) (.split 1476392191 .stop .stop)))))))))
private def holes2968 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check2968 : test f holes2968 [4813183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree2968=true := by decide +kernel
private theorem branch2968 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4813183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes2968 _ tree2968 _ _ _ st check2968
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree2989 : Tree := (.split 33554167 .stop (.move 67108335 (.move 134216669 (.move 268433337 (.move 536866673 (.split 635961343 (.move 1271922687 .stop) (.move 1271922687 .stop)))))))
private def holes2989 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check2989 : test f holes2989 [33548287,5586943,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree2989=true := by decide +kernel
private theorem branch2989 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33548287,5586943,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes2989 _ tree2989 _ _ _ st check2989
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3001 : Tree := (.move 67108335 (.move 134216669 (.move 268433337 (.move 536866673 (.split 635961343 (.split 1073733343 (.move 2147466687 .stop) .stop) (.split 1073733343 .stop .stop))))))
private def holes3001 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3001 : test f holes3001 [33554167,5586943,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16777183,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3001=true := by decide +kernel
private theorem branch3001 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,5586943,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16777183,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3001 _ tree3001 _ _ _ st check3001
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3013 : Tree := (.move 67108335 (.move 134216669 (.move 268433337 (.move 536866673 .stop))))
private def holes3013 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3013 : test f holes3013 [5586943,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,33548287,16777183,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3013=true := by decide +kernel
private theorem branch3013 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [5586943,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,33548287,16777183,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3013 _ tree3013 _ _ _ st check3013
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3021 : Tree := (.split 33548287 .stop (.split 33554167 .stop (.move 67108335 (.move 134216669 (.move 268433337 (.move 536866673 (.move 1073733345 .stop)))))))
private def holes3021 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3021 : test f holes3021 [16777183,6618127,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3021=true := by decide +kernel
private theorem branch3021 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,6618127,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3021 _ tree3021 _ _ _ st check3021
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3032 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 (.move 268433337 (.move 536866673 (.split 1073733343 .stop .stop))))) (.move 67108335 (.move 134216669 (.move 268433337 (.move 536866673 .stop)))))
private def holes3032 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3032 : test f holes3032 [33548287,6618127,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3032=true := by decide +kernel
private theorem branch3032 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33548287,6618127,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3032 _ tree3032 _ _ _ st check3032
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3045 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 (.move 268433337 (.move 536866673 .stop)))) (.move 67108335 (.move 134216669 (.move 268433337 .stop))))
private def holes3045 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3045 : test f holes3045 [6618127,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16777183,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3045=true := by decide +kernel
private theorem branch3045 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [6618127,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16777183,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3045 _ tree3045 _ _ _ st check3045
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3066 : Tree := (.split 2147483647 .stop (.move 4294967295 (.split 8319974911 (.move 16639949823 (.move 33279899645 (.move 66559799289 (.move 133119598577 (.split 266239197151 .stop .stop))))) (.move 16639949823 (.move 33279899645 (.split 33279899647 (.move 66559799295 (.move 133119598589 .stop)) (.move 66559799295 (.move 133119598589 .stop))))))))
private def holes3066 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3066 : test f holes3066 [1073733343,33554167,16777183,16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 2147466687 tree3066=true := by decide +kernel
private theorem branch3066 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1073733343,33554167,16777183,16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 2147466687) : False := by
  apply sound C f holes3066 _ tree3066 _ _ _ st check3066
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3086 : Tree := (.move 2147466687 (.split 2147483647 (.move 4294967295 (.split 8319974911 (.move 16639949823 (.move 33279899645 .stop)) (.move 16639949823 (.move 33279899645 .stop)))) (.move 4294967295 (.split 8319974911 (.move 16639949823 .stop) (.move 16639949823 .stop)))))
private def holes3086 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3086 : test f holes3086 [33554167,16777183,16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [1073733343,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 1073733344 tree3086=true := by decide +kernel
private theorem branch3086 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,16777183,16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [1073733343,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 1073733344) : False := by
  apply sound C f holes3086 _ tree3086 _ _ _ st check3086
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3102 : Tree := (.move 67108335 (.move 134216669 (.move 268433337 (.move 536866673 .stop))))
private def holes3102 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3102 : test f holes3102 [16777183,16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3102=true := by decide +kernel
private theorem branch3102 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3102 _ tree3102 _ _ _ st check3102
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3107 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 (.move 268433337 .stop))) (.move 67108335 (.move 134216669 (.move 268433337 .stop))))
private def holes3107 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3107 : test f holes3107 [16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3107=true := by decide +kernel
private theorem branch3107 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3107 _ tree3107 _ _ _ st check3107
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3119 : Tree := (.move 67108335 (.move 134216669 (.split 162303103 (.move 324606207 (.move 649212413 .stop)) (.split 260046847 (.move 520093695 (.move 1040187389 .stop)) (.move 520093695 .stop)))))
private def holes3119 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3119 : test f holes3119 [33554167,33548287,16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3119=true := by decide +kernel
private theorem branch3119 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,33548287,16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3119 _ tree3119 _ _ _ st check3119
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3131 : Tree := (.move 67108335 (.move 134216669 (.split 162303103 (.move 324606207 .stop) (.split 260046847 (.move 520093695 .stop) .stop))))
private def holes3131 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3131 : test f holes3131 [33548287,16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3131=true := by decide +kernel
private theorem branch3131 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33548287,16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3131 _ tree3131 _ _ _ st check3131
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3141 : Tree := (.move 67108335 (.move 134216669 (.split 162303103 (.move 324606207 .stop) (.split 260046847 (.move 520093695 .stop) .stop))))
private def holes3141 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3141 : test f holes3141 [33554167,16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3141=true := by decide +kernel
private theorem branch3141 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3141 _ tree3141 _ _ _ st check3141
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3150 : Tree := (.move 67108335 (.move 134216669 (.split 162303103 .stop (.split 260046847 .stop .stop))))
private def holes3150 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3150 : test f holes3150 [16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,33548287,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3150=true := by decide +kernel
private theorem branch3150 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,33548287,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3150 _ tree3150 _ _ _ st check3150
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3159 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 (.move 268433337 .stop))) (.move 67108335 (.move 134216669 (.move 268433337 .stop))))
private def holes3159 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3159 : test f holes3159 [33548287,32505793,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3159=true := by decide +kernel
private theorem branch3159 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33548287,32505793,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3159 _ tree3159 _ _ _ st check3159
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3168 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 (.move 268433337 .stop))) (.move 67108335 (.move 134216669 .stop)))
private def holes3168 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3168 : test f holes3168 [32505793,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3168=true := by decide +kernel
private theorem branch3168 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [32505793,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3168 _ tree3168 _ _ _ st check3168
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3177 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 (.split 162303103 .stop (.split 260046847 .stop .stop)))) (.move 67108335 (.move 134216669 .stop)))
private def holes3177 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3177 : test f holes3177 [33548287,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [32505793,16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3177=true := by decide +kernel
private theorem branch3177 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33548287,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [32505793,16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3177 _ tree3177 _ _ _ st check3177
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3188 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 .stop)) (.move 67108335 (.move 134216669 .stop)))
private def holes3188 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3188 : test f holes3188 [13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,32505793,16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3188=true := by decide +kernel
private theorem branch3188 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,32505793,16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3188 _ tree3188 _ _ _ st check3188
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3197 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 (.move 268433337 .stop))) (.move 67108335 (.move 134216669 (.move 268433337 .stop))))
private def holes3197 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3197 : test f holes3197 [16777183,16249951,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3197=true := by decide +kernel
private theorem branch3197 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,16249951,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3197 _ tree3197 _ _ _ st check3197
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3206 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 .stop)) (.move 67108335 (.move 134216669 .stop)))
private def holes3206 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3206 : test f holes3206 [16249951,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3206=true := by decide +kernel
private theorem branch3206 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16249951,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3206 _ tree3206 _ _ _ st check3206
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3217 : Tree := (.move 111583383 (.move 223166765 .stop))
private def holes3217 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3217 : test f holes3217 [55791691,33554167,33548287,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 55791692 tree3217=true := by decide +kernel
private theorem branch3217 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [55791691,33554167,33548287,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 55791692) : False := by
  apply sound C f holes3217 _ tree3217 _ _ _ st check3217
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3220 : Tree := (.split 89391103 (.move 178782207 .stop) (.split 105890047 (.move 211780095 .stop) (.split 162303103 .stop (.split 260046847 .stop .stop))))
private def holes3220 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3220 : test f holes3220 [33554167,33548287,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [55791691,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 55791692 tree3220=true := by decide +kernel
private theorem branch3220 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,33548287,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [55791691,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 55791692) : False := by
  apply sound C f holes3220 _ tree3220 _ _ _ st check3220
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3231 : Tree := (.split 55791691 (.move 111583383 (.move 223166765 .stop)) (.split 89391103 (.move 178782207 .stop) (.split 105890047 (.move 211780095 .stop) (.split 162303103 .stop .stop))))
private def holes3231 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3231 : test f holes3231 [33548287,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3231=true := by decide +kernel
private theorem branch3231 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33548287,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3231 _ tree3231 _ _ _ st check3231
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3245 : Tree := (.split 55791691 (.move 111583383 (.move 223166765 .stop)) (.split 89391103 (.move 178782207 .stop) (.split 105890047 (.move 211780095 .stop) (.split 162303103 .stop .stop))))
private def holes3245 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3245 : test f holes3245 [33554167,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3245=true := by decide +kernel
private theorem branch3245 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3245 _ tree3245 _ _ _ st check3245
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3258 : Tree := (.split 55791691 (.move 111583383 .stop) (.split 89391103 (.move 178782207 .stop) (.split 105890047 .stop (.split 162303103 .stop .stop))))
private def holes3258 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3258 : test f holes3258 [16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,33548287,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3258=true := by decide +kernel
private theorem branch3258 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,33548287,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3258 _ tree3258 _ _ _ st check3258
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3271 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 .stop)) (.move 67108335 (.move 134216669 .stop)))
private def holes3271 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3271 : test f holes3271 [33548287,32505793,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3271=true := by decide +kernel
private theorem branch3271 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33548287,32505793,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3271 _ tree3271 _ _ _ st check3271
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3278 : Tree := (.split 33554167 (.move 67108335 (.move 134216669 .stop)) (.move 67108335 (.move 134216669 .stop)))
private def holes3278 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3278 : test f holes3278 [32505793,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3278=true := by decide +kernel
private theorem branch3278 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [32505793,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3278 _ tree3278 _ _ _ st check3278
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3287 : Tree := (.split 55791691 (.move 111583383 .stop) (.split 89391103 (.move 178782207 .stop) (.split 105890047 .stop (.split 162303103 .stop .stop))))
private def holes3287 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3287 : test f holes3287 [33554167,33548287,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3287=true := by decide +kernel
private theorem branch3287 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,33548287,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3287 _ tree3287 _ _ _ st check3287
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3298 : Tree := (.split 55791691 (.move 111583383 .stop) (.split 89391103 .stop (.split 105890047 .stop .stop)))
private def holes3298 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3298 : test f holes3298 [33548287,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3298=true := by decide +kernel
private theorem branch3298 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33548287,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3298 _ tree3298 _ _ _ st check3298
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3307 : Tree := (.split 55791691 (.move 111583383 .stop) (.split 89391103 .stop (.split 105890047 .stop .stop)))
private def holes3307 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3307 : test f holes3307 [33554167,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3307=true := by decide +kernel
private theorem branch3307 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33554167,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3307 _ tree3307 _ _ _ st check3307
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3315 : Tree := (.split 55791691 (.move 111583383 .stop) (.split 89391103 .stop .stop))
private def holes3315 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3315 : test f holes3315 [4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,33548287,32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168 tree3315=true := by decide +kernel
private theorem branch3315 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33554167,33548287,32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33554168) : False := by
  apply sound C f holes3315 _ tree3315 _ _ _ st check3315
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3325 : Tree := (.split 38505463 (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop)) (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop)))
private def holes3325 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3325 : test f holes3325 [33548287,16777183,4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3325=true := by decide +kernel
private theorem branch3325 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33548287,16777183,4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3325 _ tree3325 _ _ _ st check3325
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3336 : Tree := (.split 38505463 (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop)) (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop)))
private def holes3336 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3336 : test f holes3336 [16777183,4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3336=true := by decide +kernel
private theorem branch3336 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3336 _ tree3336 _ _ _ st check3336
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3348 : Tree := (.split 38505463 (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop)) (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop)))
private def holes3348 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3348 : test f holes3348 [33548287,4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3348=true := by decide +kernel
private theorem branch3348 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33548287,4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3348 _ tree3348 _ _ _ st check3348
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3359 : Tree := (.split 38505463 (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop)) (.split 67108351 .stop .stop))
private def holes3359 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3359 : test f holes3359 [4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16777183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288 tree3359=true := by decide +kernel
private theorem branch3359 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [33548287,16777183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 33548288) : False := by
  apply sound C f holes3359 _ tree3359 _ _ _ st check3359
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3371 : Tree := (.split 33548287 (.move 67096575 (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop))) (.move 67096575 (.split 67108351 (.move 134216703 .stop) (.move 134216703 .stop))))
private def holes3371 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3371 : test f holes3371 [16777183,5586943,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3371=true := by decide +kernel
private theorem branch3371 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,5586943,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3371 _ tree3371 _ _ _ st check3371
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3384 : Tree := (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop))
private def holes3384 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3384 : test f holes3384 [5586943,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3384=true := by decide +kernel
private theorem branch3384 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [5586943,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3384 _ tree3384 _ _ _ st check3384
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3391 : Tree := (.split 16777183 (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop)) (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop)))
private def holes3391 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3391 : test f holes3391 [6618127,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 13236255 tree3391=true := by decide +kernel
private theorem branch3391 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [6618127,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 13236255) : False := by
  apply sound C f holes3391 _ tree3391 _ _ _ st check3391
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3406 : Tree := (.split 33548287 (.move 67096575 (.move 134193149 .stop)) (.move 67096575 (.move 134193149 .stop)))
private def holes3406 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3406 : test f holes3406 [16777183,16252801,13663231,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3406=true := by decide +kernel
private theorem branch3406 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,16252801,13663231,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3406 _ tree3406 _ _ _ st check3406
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3413 : Tree := (.split 33548287 (.move 67096575 (.move 134193149 .stop)) (.move 67096575 (.move 134193149 .stop)))
private def holes3413 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3413 : test f holes3413 [16252801,13663231,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3413=true := by decide +kernel
private theorem branch3413 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16252801,13663231,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3413 _ tree3413 _ _ _ st check3413
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3420 : Tree := (.split 16777183 (.split 33548287 (.move 67096575 (.move 134193149 .stop)) (.move 67096575 (.move 134193149 .stop))) (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop)))
private def holes3420 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3420 : test f holes3420 [13663231,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16252801,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16252802 tree3420=true := by decide +kernel
private theorem branch3420 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [13663231,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16252801,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16252802) : False := by
  apply sound C f holes3420 _ tree3420 _ _ _ st check3420
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3434 : Tree := (.split 16777183 (.split 33548287 (.move 67096575 (.move 134193149 .stop)) (.move 67096575 (.move 134193149 .stop))) (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop)))
private def holes3434 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3434 : test f holes3434 [16252801,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [13663231,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16252802 tree3434=true := by decide +kernel
private theorem branch3434 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16252801,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [13663231,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16252802) : False := by
  apply sound C f holes3434 _ tree3434 _ _ _ st check3434
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3447 : Tree := (.split 16777183 (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop)) (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop)))
private def holes3447 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3447 : test f holes3447 [8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16252801,13663231,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16252802 tree3447=true := by decide +kernel
private theorem branch3447 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16252801,13663231,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16252802) : False := by
  apply sound C f holes3447 _ tree3447 _ _ _ st check3447
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3460 : Tree := (.split 16777183 (.move 33554367 (.split 67108351 .stop .stop)) (.move 33554367 (.split 67108351 .stop .stop)))
private def holes3460 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3460 : test f holes3460 [16249951,13663231,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16249952 tree3460=true := by decide +kernel
private theorem branch3460 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16249951,13663231,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16249952) : False := by
  apply sound C f holes3460 _ tree3460 _ _ _ st check3460
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3470 : Tree := (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop))
private def holes3470 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3470 : test f holes3470 [16777183,13663231,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16249951,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3470=true := by decide +kernel
private theorem branch3470 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,13663231,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16249951,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3470 _ tree3470 _ _ _ st check3470
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3475 : Tree := (.split 32505793 (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop)) (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop)))
private def holes3475 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3475 : test f holes3475 [13663231,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,16249951,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3475=true := by decide +kernel
private theorem branch3475 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [13663231,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,16249951,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3475 _ tree3475 _ _ _ st check3475
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3487 : Tree := (.split 16777183 (.move 33554367 (.split 67108351 .stop .stop)) (.move 33554367 (.split 67108351 .stop .stop)))
private def holes3487 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3487 : test f holes3487 [16249951,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [13663231,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16249952 tree3487=true := by decide +kernel
private theorem branch3487 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16249951,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [13663231,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16249952) : False := by
  apply sound C f holes3487 _ tree3487 _ _ _ st check3487
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3497 : Tree := (.split 33548287 (.split 55791691 .stop .stop) (.split 55791691 .stop .stop))
private def holes3497 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3497 : test f holes3497 [16777183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16249951,13663231,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3497=true := by decide +kernel
private theorem branch3497 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16249951,13663231,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3497 _ tree3497 _ _ _ st check3497
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3504 : Tree := (.split 32505793 (.split 33548287 (.move 67096575 .stop) (.move 67096575 .stop)) (.split 33548287 (.split 55791691 .stop .stop) (.split 55791691 .stop .stop)))
private def holes3504 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3504 : test f holes3504 [524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,16249951,13663231,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184 tree3504=true := by decide +kernel
private theorem branch3504 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16777183,16249951,13663231,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 16777184) : False := by
  apply sound C f holes3504 _ tree3504 _ _ _ st check3504
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3521 : Tree := (.split 4813183 (.move 9626367 (.move 19252733 (.split 33554167 .stop .stop))) (.move 9626367 (.move 19252733 .stop)))
private def holes3521 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3521 : test f holes3521 [4194271,720763,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 4194272 tree3521=true := by decide +kernel
private theorem branch3521 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,720763,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes3521 _ tree3521 _ _ _ st check3521
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3530 : Tree := (.split 4813183 (.move 9626367 (.move 19252733 .stop)) (.split 8126401 (.split 16252801 .stop .stop) (.move 16252803 .stop)))
private def holes3530 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3530 : test f holes3530 [720763,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [4194271,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 4194272 tree3530=true := by decide +kernel
private theorem branch3530 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [720763,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [4194271,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes3530 _ tree3530 _ _ _ st check3530
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3542 : Tree := (.move 3309063 (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)))
private def holes3542 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3542 : test f holes3542 [1654531,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 1654532 tree3542=true := by decide +kernel
private theorem branch3542 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1654531,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 1654532) : False := by
  apply sound C f holes3542 _ tree3542 _ _ _ st check3542
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3550 : Tree := (.split 4194271 (.split 4813183 (.move 9626367 .stop) (.move 9626367 .stop)) (.split 4813183 (.move 9626367 .stop) (.split 8126401 .stop .stop)))
private def holes3550 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3550 : test f holes3550 [1799731,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [1654531,720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 3599463 tree3550=true := by decide +kernel
private theorem branch3550 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1799731,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [1654531,720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 3599463) : False := by
  apply sound C f holes3550 _ tree3550 _ _ _ st check3550
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3564 : Tree := (.split 4813183 (.move 9626367 .stop) (.split 5586943 (.move 11173887 .stop) (.split 6618127 .stop (.move 13236255 .stop))))
private def holes3564 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3564 : test f holes3564 [4194271,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [1799731,1654531,720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 4194272 tree3564=true := by decide +kernel
private theorem branch3564 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [1799731,1654531,720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes3564 _ tree3564 _ _ _ st check3564
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3574 : Tree := (.split 4813183 (.move 9626367 .stop) (.split 5586943 (.move 11173887 .stop) (.split 6618127 .stop (.split 8126401 .stop .stop))))
private def holes3574 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3574 : test f holes3574 [131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [4194271,1799731,1654531,720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 4194272 tree3574=true := by decide +kernel
private theorem branch3574 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [4194271,1799731,1654531,720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 4194272) : False := by
  apply sound C f holes3574 _ tree3574 _ _ _ st check3574
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree2953 : Tree := (.split 524287 (.split 720763 .stop (.split 1048573 .stop (.split 1654531 .stop (.split 1799731 .stop (.move 3599463 (.split 4194271 (.split 4813183 (.move 9626367 (.split 16777183 .stop (.hole 0))) (.split 5586943 (.move 11173887 (.split 16777183 .stop (.split 33548287 (.hole 1) (.split 33554167 (.hole 2) (.hole 3))))) (.split 6618127 (.move 13236255 (.split 16777183 (.hole 4) (.split 33548287 (.hole 5) (.hole 6)))) (.move 13236255 (.split 13663231 (.split 16249951 (.split 16777183 (.split 33554167 (.move 67108335 (.move 134216669 (.move 268433337 (.move 536866673 (.split 1073733343 (.move 2147466687 (.hole 7)) (.hole 8)))))) (.hole 9)) (.hole 10)) (.split 16777183 (.split 33548287 (.split 33554167 (.hole 11) (.hole 12)) (.split 33554167 (.hole 13) (.hole 14))) (.split 32505793 (.split 33548287 (.hole 15) (.hole 16)) (.split 33548287 (.hole 17) (.hole 18))))) (.split 16249951 (.split 16777183 (.hole 19) (.hole 20)) (.split 16777183 (.split 33548287 (.split 33554167 (.split 55791691 (.hole 21) (.hole 22)) (.hole 23)) (.split 33554167 (.hole 24) (.hole 25))) (.split 32505793 (.split 33548287 (.hole 26) (.hole 27)) (.split 33548287 (.split 33554167 (.hole 28) (.hole 29)) (.split 33554167 (.hole 30) (.hole 31))))))))))) (.split 4813183 (.move 9626367 (.split 16777183 (.split 33548287 (.hole 32) (.hole 33)) (.split 33548287 (.hole 34) (.hole 35)))) (.split 5586943 (.move 11173887 (.split 16777183 (.hole 36) (.hole 37))) (.split 6618127 (.move 13236255 (.hole 38)) (.split 8126401 (.split 13663231 (.split 16252801 (.split 16777183 (.hole 39) (.hole 40)) (.hole 41)) (.split 16252801 (.hole 42) (.hole 43))) (.split 13663231 (.split 16249951 (.hole 44) (.split 16777183 (.hole 45) (.hole 46))) (.split 16249951 (.hole 47) (.split 16777183 (.hole 48) (.hole 49)))))))))))))) (.split 720763 (.move 1441527 (.move 2883053 (.split 4194271 (.hole 50) (.hole 51)))) (.move 1441527 (.split 1654531 (.hole 52) (.split 1799731 (.move 3599463 (.hole 53)) (.move 3599463 (.split 4194271 (.hole 54) (.hole 55))))))))
private def holes2953 : List (List ℕ × List ℕ × ℕ) := [([4813183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([33548287,5586943,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([33554167,5586943,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33548287,16777183,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([5586943,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33554167,33548287,16777183,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([16777183,6618127,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([33548287,6618127,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([6618127,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33548287,16777183,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([1073733343,33554167,16777183,16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],2147466687),([33554167,16777183,16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[1073733343,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],1073733344),([16777183,16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33554167,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([16249951,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([33554167,33548287,16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([33548287,16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33554167,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([33554167,16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33548287,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([16777183,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33554167,33548287,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([33548287,32505793,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([32505793,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33548287,16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([33548287,13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[32505793,16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([13663231,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33548287,32505793,16777183,16249951,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([16777183,16249951,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([16249951,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([55791691,33554167,33548287,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],55791692),([33554167,33548287,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[55791691,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],55791692),([33548287,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33554167,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([33554167,16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33548287,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([16777183,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33554167,33548287,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([33548287,32505793,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([32505793,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33548287,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([33554167,33548287,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([33548287,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33554167,32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([33554167,4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33548287,32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([4194271,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33554167,33548287,32505793,16777183,16249951,13663231,6618127,5586943,4813183,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33554168),([33548287,16777183,4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([16777183,4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33548287,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([33548287,4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([4813183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[33548287,16777183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],33548288),([16777183,5586943,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([5586943,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([6618127,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],13236255),([16777183,16252801,13663231,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([16252801,13663231,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([13663231,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16252801,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16252802),([16252801,8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[13663231,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16252802),([8126401,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16252801,13663231,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16252802),([16249951,13663231,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16249952),([16777183,13663231,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16249951,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([13663231,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,16249951,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([16249951,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[13663231,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16249952),([16777183,524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16249951,13663231,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([524287,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16777183,16249951,13663231,8126401,6618127,5586943,4813183,4194271,1799731,1654531,1048573,720763,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],16777184),([4194271,720763,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],4194272),([720763,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[4194271,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],4194272),([1654531,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],1654532),([1799731,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[1654531,720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],3599463),([4194271,131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[1799731,1654531,720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],4194272),([131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[4194271,1799731,1654531,720763,524287,349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],4194272)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check2953 : test f holes2953 [131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 349184 tree2953=true := by decide +kernel
private theorem branch2953 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37] 349184) : False := by
  apply sound C f holes2953 _ tree2953 _ _ _ st check2953
  intro z hz
  simp only [holes2953,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch2968 C
  · exact branch2989 C
  · exact branch3001 C
  · exact branch3013 C
  · exact branch3021 C
  · exact branch3032 C
  · exact branch3045 C
  · exact branch3066 C
  · exact branch3086 C
  · exact branch3102 C
  · exact branch3107 C
  · exact branch3119 C
  · exact branch3131 C
  · exact branch3141 C
  · exact branch3150 C
  · exact branch3159 C
  · exact branch3168 C
  · exact branch3177 C
  · exact branch3188 C
  · exact branch3197 C
  · exact branch3206 C
  · exact branch3217 C
  · exact branch3220 C
  · exact branch3231 C
  · exact branch3245 C
  · exact branch3258 C
  · exact branch3271 C
  · exact branch3278 C
  · exact branch3287 C
  · exact branch3298 C
  · exact branch3307 C
  · exact branch3315 C
  · exact branch3325 C
  · exact branch3336 C
  · exact branch3348 C
  · exact branch3359 C
  · exact branch3371 C
  · exact branch3384 C
  · exact branch3391 C
  · exact branch3406 C
  · exact branch3413 C
  · exact branch3420 C
  · exact branch3434 C
  · exact branch3447 C
  · exact branch3460 C
  · exact branch3470 C
  · exact branch3475 C
  · exact branch3487 C
  · exact branch3497 C
  · exact branch3504 C
  · exact branch3521 C
  · exact branch3530 C
  · exact branch3542 C
  · exact branch3550 C
  · exact branch3564 C
  · exact branch3574 C
private def tree3585 : Tree := (.split 253951 (.split 507901 (.split 524287 (.split 720763 (.split 1048573 .stop (.move 2097147 (.move 4194293 (.move 8388585 (.move 16777169 (.split 16777183 (.move 33554367 .stop) (.move 33554367 .stop))))))) (.split 1048573 (.split 1799731 (.move 3599463 (.move 7198925 (.move 14397849 (.move 28795697 .stop)))) (.move 3599463 (.move 7198925 (.split 13663231 .stop .stop)))) (.split 1799731 (.move 3599463 (.move 7198925 (.move 14397849 .stop))) (.move 3599463 (.move 7198925 (.split 13663231 .stop .stop)))))) (.split 720763 (.move 1441527 (.move 2883053 (.move 5766105 .stop))) (.move 1441527 (.split 1799731 (.move 3599463 .stop) (.move 3599463 .stop))))) (.split 524287 (.split 720763 (.split 1048573 (.move 2097147 (.move 4194293 (.split 8126431 (.split 16252861 .stop .stop) .stop))) (.move 2097147 (.move 4194293 (.split 8126431 .stop .stop)))) (.split 1048573 (.split 1799731 (.move 3599463 (.move 7198925 .stop)) (.move 3599463 (.move 7198925 .stop))) (.split 1799731 (.move 3599463 (.move 7198925 .stop)) (.move 3599463 (.move 7198925 .stop))))) (.split 720763 (.move 1441527 (.move 2883053 .stop)) (.move 1441527 (.split 1799731 (.move 3599463 .stop) (.move 3599463 .stop)))))) (.split 300823 (.split 524287 (.split 720763 (.split 1048573 (.move 2097147 (.split 2406583 (.move 4813167 (.move 9626333 .stop)) (.move 4813167 (.move 9626333 .stop)))) (.move 2097147 (.split 2406583 (.move 4813167 .stop) (.move 4813167 .stop)))) (.split 1048573 (.split 1799731 (.split 2406583 (.move 4813167 .stop) (.move 4813167 .stop)) (.split 2406583 (.move 4813167 .stop) (.move 4813167 .stop))) (.split 1799731 (.split 2406583 (.move 4813167 .stop) (.move 4813167 .stop)) (.split 2406583 (.move 4813167 .stop) (.move 4813167 .stop))))) (.split 720763 (.move 1441527 (.split 2406583 .stop .stop)) (.move 1441527 (.split 1799731 .stop .stop)))) (.split 349183 (.split 524287 (.split 1048573 (.move 2097147 (.move 4194293 .stop)) (.move 2097147 (.move 4194293 .stop))) (.move 1048575 (.move 2097149 .stop))) (.split 524287 (.split 720763 (.split 1048573 (.move 2097147 (.move 4194293 .stop)) (.move 2097147 .stop)) (.split 1048573 (.split 1654531 (.move 3309063 .stop) (.split 1799731 (.move 3599463 .stop) (.move 3599463 .stop))) (.split 1654531 .stop (.split 1799731 (.move 3599463 .stop) (.move 3599463 .stop))))) (.split 720763 (.move 1441527 .stop) (.move 1441527 .stop))))))
private def holes3585 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3585 : test f holes3585 [40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [131071,63487,3967,991,619,439,379,151,127,109,61,43,37] 131072 tree3585=true := by decide +kernel
private theorem branch3585 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [131071,63487,3967,991,619,439,379,151,127,109,61,43,37] 131072) : False := by
  apply sound C f holes3585 _ tree3585 _ _ _ st check3585
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3764 : Tree := (.split 63487 (.move 126975 (.split 131071 (.move 262143 (.move 524285 (.split 524287 (.split 720763 (.split 1048573 (.move 2097147 (.split 4194271 .stop .stop)) (.move 2097147 .stop)) (.split 1048573 (.move 2097147 (.split 4194271 .stop .stop)) (.move 2097147 .stop))) (.split 720763 (.move 1441527 (.move 2883053 .stop)) (.move 1441527 (.move 2883053 .stop)))))) (.move 262143 (.move 524285 (.split 524287 (.split 720763 (.split 1048573 .stop .stop) (.split 1048573 .stop .stop)) (.split 720763 .stop (.move 1441527 .stop))))))) (.move 126975 (.split 131071 (.split 253951 (.split 507901 (.split 524287 (.split 720763 (.split 1048573 .stop .stop) (.split 1048573 .stop .stop)) (.split 720763 .stop (.move 1441527 .stop))) (.split 524287 (.split 720763 (.split 1048573 .stop .stop) (.split 1048573 .stop .stop)) (.split 720763 .stop .stop))) (.split 300823 (.split 524287 (.split 720763 .stop (.split 1048573 .stop .stop)) (.split 720763 .stop .stop)) (.split 349183 (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop)) (.split 524287 (.split 720763 .stop (.split 1048573 .stop .stop)) (.split 720763 .stop .stop))))) (.split 253951 (.split 507901 .stop .stop) (.split 300823 (.split 524287 .stop .stop) (.split 349183 (.split 524287 .stop .stop) (.split 524287 .stop .stop)))))))
private def holes3764 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3764 : test f holes3764 [16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [40903,3967,991,619,439,379,151,127,109,61,43,37] 40904 tree3764=true := by decide +kernel
private theorem branch3764 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [40903,3967,991,619,439,379,151,127,109,61,43,37] 40904) : False := by
  apply sound C f holes3764 _ tree3764 _ _ _ st check3764
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3874 : Tree := (.move 32763 (.split 40903 (.split 63487 (.move 126975 (.split 131071 (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop)) (.split 262111 (.split 524221 .stop .stop) .stop))) (.move 126975 (.split 131071 (.split 253951 (.split 262111 (.split 507901 .stop .stop) (.split 507901 .stop .stop)) .stop) (.split 253951 .stop .stop)))) (.split 63487 (.move 126975 (.split 131071 (.split 262111 .stop .stop) (.split 262111 .stop .stop))) (.move 126975 (.split 131071 (.split 253951 .stop .stop) (.split 253951 .stop .stop))))))
private def holes3874 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3874 : test f holes3874 [8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16381,3967,991,619,439,379,151,127,109,61,43,37] 16382 tree3874=true := by decide +kernel
private theorem branch3874 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [16381,3967,991,619,439,379,151,127,109,61,43,37] 16382) : False := by
  apply sound C f holes3874 _ tree3874 _ _ _ st check3874
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3921 : Tree := (.move 16383 (.move 32765 (.split 40903 (.split 63487 (.move 126975 .stop) .stop) (.split 63487 .stop .stop))))
private def holes3921 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3921 : test f holes3921 [5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [8191,3967,991,619,439,379,151,127,109,61,43,37] 8192 tree3921=true := by decide +kernel
private theorem branch3921 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [8191,3967,991,619,439,379,151,127,109,61,43,37] 8192) : False := by
  apply sound C f holes3921 _ tree3921 _ _ _ st check3921
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3931 : Tree := (.split 8191 (.split 16381 (.move 32763 (.split 63487 (.split 112507 .stop .stop) .stop)) (.move 32763 (.split 63487 .stop .stop))) (.move 16383 (.move 32765 .stop)))
private def holes3931 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3931 : test f holes3931 [2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [5113,3967,991,619,439,379,151,127,109,61,43,37] 5114 tree3931=true := by decide +kernel
private theorem branch3931 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2557,1279,1213,607,31,19,3,7,11,13,79,157,313] [5113,3967,991,619,439,379,151,127,109,61,43,37] 5114) : False := by
  apply sound C f holes3931 _ tree3931 _ _ _ st check3931
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3946 : Tree := (.split 3967 (.split 7933 (.split 8191 (.split 16381 (.move 32763 (.split 40927 (.split 63463 (.split 81853 .stop .stop) (.split 81853 .stop .stop)) (.split 63463 .stop .stop))) (.move 32763 (.split 40927 (.split 63463 .stop .stop) (.split 63463 .stop .stop)))) (.move 16383 (.move 32765 .stop))) (.split 8191 (.split 16381 (.move 32763 (.split 40927 .stop .stop)) (.move 32763 .stop)) (.move 16383 (.move 32765 .stop)))) (.move 7935 (.split 8191 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.move 16383 .stop))))
private def holes3946 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3946 : test f holes3946 [1279,1213,607,31,19,3,7,11,13,79,157,313] [2557,991,619,439,379,151,127,109,61,43,37] 2558 tree3946=true := by decide +kernel
private theorem branch3946 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1279,1213,607,31,19,3,7,11,13,79,157,313] [2557,991,619,439,379,151,127,109,61,43,37] 2558) : False := by
  apply sound C f holes3946 _ tree3946 _ _ _ st check3946
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree3994 : Tree := (.split 3517 (.split 3967 (.split 7933 (.split 8191 (.split 16381 (.move 32763 (.split 63463 (.split 112543 .stop .stop) (.split 112543 .stop .stop))) (.move 32763 (.split 63463 .stop .stop))) (.move 16383 (.move 32765 .stop))) (.split 8191 (.split 16381 (.move 32763 (.move 65525 .stop)) (.move 32763 (.move 65525 .stop))) (.move 16383 (.move 32765 .stop)))) (.move 7935 (.split 8191 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.move 16383 .stop)))) (.split 3967 (.split 7933 (.split 8191 (.split 14071 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.split 16381 (.move 32763 .stop) (.move 32763 .stop))) (.split 14071 (.move 28143 .stop) (.move 28143 .stop))) (.split 8191 (.split 14071 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.split 16381 (.move 32763 .stop) (.move 32763 .stop))) (.split 14071 (.move 28143 .stop) .stop))) (.move 7935 (.split 8191 (.split 14071 (.split 16381 .stop .stop) .stop) (.split 14071 .stop .stop)))))
private def holes3994 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check3994 : test f holes3994 [1759,1213,607,31,19,3,7,11,13,79,157,313] [1279,991,619,439,379,151,127,109,61,43,37] 1760 tree3994=true := by decide +kernel
private theorem branch3994 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1759,1213,607,31,19,3,7,11,13,79,157,313] [1279,991,619,439,379,151,127,109,61,43,37] 1760) : False := by
  apply sound C f holes3994 _ tree3994 _ _ _ st check3994
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4079 : Tree := (.move 3519 (.split 3967 (.split 5119 (.split 7933 (.split 8191 (.split 16381 (.move 32763 .stop) .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop))) (.split 7039 (.split 7933 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop))) (.split 7933 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop))))) (.split 5119 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 7039 .stop (.split 8191 (.split 16381 .stop .stop) .stop)))))
private def holes4079 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4079 : test f holes4079 [1213,607,31,19,3,7,11,13,79,157,313] [1759,1279,991,619,439,379,151,127,109,61,43,37] 1760 tree4079=true := by decide +kernel
private theorem branch4079 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1213,607,31,19,3,7,11,13,79,157,313] [1759,1279,991,619,439,379,151,127,109,61,43,37] 1760) : False := by
  apply sound C f holes4079 _ tree4079 _ _ _ st check4079
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4137 : Tree := (.split 1279 (.split 2557 (.split 3967 (.split 5113 (.split 7933 (.split 8191 (.split 16381 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)) (.split 19423 (.move 38847 .stop) (.move 38847 .stop))) (.move 16383 (.split 19423 (.move 38847 .stop) .stop))) (.split 8191 (.split 16381 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)) (.split 19423 (.move 38847 .stop) (.move 38847 .stop))) (.move 16383 .stop))) (.split 7933 (.split 8191 (.split 16381 (.split 19423 (.move 38847 .stop) (.move 38847 .stop)) (.split 19423 (.move 38847 .stop) .stop)) (.move 16383 .stop)) (.split 8191 (.split 16381 (.split 19423 .stop .stop) .stop) (.move 16383 .stop)))) (.split 5113 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)))) (.split 3967 (.split 7933 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop))) (.move 7935 .stop))) (.split 1759 (.split 3517 (.split 3967 (.split 7933 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) .stop) (.move 7935 .stop)) (.split 3967 (.split 7933 .stop .stop) (.move 7935 .stop))) (.move 3519 (.split 3967 (.split 5119 (.split 7933 .stop .stop) (.split 7039 .stop .stop)) (.split 5119 (.split 8191 .stop .stop) .stop)))))
private def holes4137 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4137 : test f holes4137 [607,31,19,3,7,11,13,79,157,313] [1213,991,619,439,379,151,127,109,61,43,37] 1214 tree4137=true := by decide +kernel
private theorem branch4137 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [607,31,19,3,7,11,13,79,157,313] [1213,991,619,439,379,151,127,109,61,43,37] 1214) : False := by
  apply sound C f holes4137 _ tree4137 _ _ _ st check4137
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4257 : Tree := (.split 619 (.split 1237 (.split 2473 (.split 3343 (.move 6687 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop))) (.move 6687 (.split 8191 (.split 16381 .stop .stop) .stop))) (.split 3343 (.move 6687 .stop) (.move 6687 .stop))) (.move 2475 (.split 3343 (.split 4951 .stop .stop) (.split 4951 .stop .stop)))) (.split 991 (.split 1279 (.split 2557 (.split 3343 (.split 5113 (.split 7927 (.split 8191 (.split 16381 .stop .stop) .stop) .stop) (.split 7927 .stop .stop)) (.split 5113 (.split 7927 .stop .stop) (.split 7927 .stop .stop))) (.split 3343 (.move 6687 .stop) (.move 6687 .stop))) (.split 1759 (.split 3517 (.move 7035 .stop) (.move 7035 .stop)) (.split 2089 (.split 4177 .stop .stop) (.split 3343 (.split 5119 .stop .stop) (.split 5119 .stop .stop))))) (.split 1279 (.split 2557 (.split 3343 (.split 3967 (.split 5113 .stop .stop) .stop) (.split 3967 (.split 5113 .stop .stop) (.split 5113 .stop .stop))) (.split 3343 (.split 3967 .stop .stop) (.split 3967 (.split 7933 .stop .stop) .stop))) (.split 1759 (.split 3517 .stop .stop) (.split 2089 (.split 3967 .stop .stop) (.split 3343 .stop .stop))))))
private def holes4257 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4257 : test f holes4257 [31,19,3,7,11,13,79,157,313] [607,439,379,151,127,109,61,43,37] 608 tree4257=true := by decide +kernel
private theorem branch4257 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [31,19,3,7,11,13,79,157,313] [607,439,379,151,127,109,61,43,37] 608) : False := by
  apply sound C f holes4257 _ tree4257 _ _ _ st check4257
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4372 : Tree := (.split 127 .stop (.move 255 (.move 509 (.move 1017 (.move 2033 (.move 4065 (.move 8129 (.split 8191 .stop (.move 16383 (.move 32765 (.split 55807 .stop (.move 111615 (.split 131071 .stop (.move 262143 (.split 516223 (.split 524287 .stop (.move 1048575 (.move 2097149 (.move 4194297 .stop)))) (.split 524287 (.split 1048573 (.move 2097147 (.move 4194293 (.move 8388585 (.move 16777169 .stop)))) (.move 2097147 (.move 4194293 (.move 8388585 .stop)))) (.move 1048575 (.move 2097149 (.move 4194297 .stop)))))))))))))))))))
private def holes4372 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4372 : test f holes4372 [109,37,19,3,7,11,13,79,157,313] [73,43,31] 110 tree4372=true := by decide +kernel
private theorem branch4372 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [109,37,19,3,7,11,13,79,157,313] [73,43,31] 110) : False := by
  apply sound C f holes4372 _ tree4372 _ _ _ st check4372
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4435 : Tree := (.move 524285 (.split 524287 (.split 1048573 (.move 2097147 (.move 4194293 .stop)) (.move 2097147 (.move 4194293 .stop))) (.move 1048575 (.move 2097149 .stop))))
private def holes4435 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4435 : test f holes4435 [112507,9397,2557,1279,127,37,19,3,7,11,13,79,157,313] [131071,18793,8191,5113,1627,739,439,109,73,43,31] 262143 tree4435=true := by decide +kernel
private theorem branch4435 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [112507,9397,2557,1279,127,37,19,3,7,11,13,79,157,313] [131071,18793,8191,5113,1627,739,439,109,73,43,31] 262143) : False := by
  apply sound C f holes4435 _ tree4435 _ _ _ st check4435
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4450 : Tree := (.split 524287 (.split 1048573 (.move 2097147 (.split 4194271 .stop .stop)) (.move 2097147 (.split 4194271 .stop .stop))) (.move 1048575 (.move 2097149 .stop)))
private def holes4450 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4450 : test f holes4450 [131071,9397,2557,1279,127,37,19,3,7,11,13,79,157,313] [112507,18793,8191,5113,1627,739,439,109,73,43,31] 524285 tree4450=true := by decide +kernel
private theorem branch4450 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [131071,9397,2557,1279,127,37,19,3,7,11,13,79,157,313] [112507,18793,8191,5113,1627,739,439,109,73,43,31] 524285) : False := by
  apply sound C f holes4450 _ tree4450 _ _ _ st check4450
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4463 : Tree := (.move 262143 (.move 524285 (.split 524287 (.split 1048573 (.move 2097147 .stop) .stop) (.move 1048575 .stop))))
private def holes4463 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4463 : test f holes4463 [9397,2557,1279,127,37,19,3,7,11,13,79,157,313] [131071,112507,18793,8191,5113,1627,739,439,109,73,43,31] 131072 tree4463=true := by decide +kernel
private theorem branch4463 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9397,2557,1279,127,37,19,3,7,11,13,79,157,313] [131071,112507,18793,8191,5113,1627,739,439,109,73,43,31] 131072) : False := by
  apply sound C f holes4463 _ tree4463 _ _ _ st check4463
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4476 : Tree := (.split 112507 .stop (.split 131071 (.move 262143 .stop) .stop))
private def holes4476 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4476 : test f holes4476 [75181,37591,2557,1279,127,37,19,3,7,11,13,79,157,313] [9397,8191,5113,1627,739,439,109,73,43,31] 75182 tree4476=true := by decide +kernel
private theorem branch4476 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [75181,37591,2557,1279,127,37,19,3,7,11,13,79,157,313] [9397,8191,5113,1627,739,439,109,73,43,31] 75182) : False := by
  apply sound C f holes4476 _ tree4476 _ _ _ st check4476
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4482 : Tree := (.split 112507 .stop .stop)
private def holes4482 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4482 : test f holes4482 [37591,2557,1279,127,37,19,3,7,11,13,79,157,313] [75181,9397,8191,5113,1627,739,439,109,73,43,31] 75182 tree4482=true := by decide +kernel
private theorem branch4482 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [37591,2557,1279,127,37,19,3,7,11,13,79,157,313] [75181,9397,8191,5113,1627,739,439,109,73,43,31] 75182) : False := by
  apply sound C f holes4482 _ tree4482 _ _ _ st check4482
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4485 : Tree := (.move 75183 (.split 112507 .stop .stop))
private def holes4485 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4485 : test f holes4485 [2557,1279,127,37,19,3,7,11,13,79,157,313] [37591,9397,8191,5113,1627,739,439,109,73,43,31] 37592 tree4485=true := by decide +kernel
private theorem branch4485 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2557,1279,127,37,19,3,7,11,13,79,157,313] [37591,9397,8191,5113,1627,739,439,109,73,43,31] 37592) : False := by
  apply sound C f holes4485 _ tree4485 _ _ _ st check4485
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4496 : Tree := (.split 81853 (.split 131071 .stop .stop) (.split 131071 .stop .stop))
private def holes4496 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4496 : test f holes4496 [40927,18793,16381,9397,8191,1279,127,37,19,3,7,11,13,79,157,313] [2557,1627,739,439,109,73,43,31] 40928 tree4496=true := by decide +kernel
private theorem branch4496 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [40927,18793,16381,9397,8191,1279,127,37,19,3,7,11,13,79,157,313] [2557,1627,739,439,109,73,43,31] 40928) : False := by
  apply sound C f holes4496 _ tree4496 _ _ _ st check4496
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4503 : Tree := (.move 81855 .stop)
private def holes4503 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4503 : test f holes4503 [18793,16381,9397,8191,1279,127,37,19,3,7,11,13,79,157,313] [40927,2557,1627,739,439,109,73,43,31] 40928 tree4503=true := by decide +kernel
private theorem branch4503 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [18793,16381,9397,8191,1279,127,37,19,3,7,11,13,79,157,313] [40927,2557,1627,739,439,109,73,43,31] 40928) : False := by
  apply sound C f holes4503 _ tree4503 _ _ _ st check4503
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4505 : Tree := (.move 37587 (.split 40927 (.split 81853 .stop .stop) (.move 81855 .stop)))
private def holes4505 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4505 : test f holes4505 [16381,9397,8191,1279,127,37,19,3,7,11,13,79,157,313] [18793,2557,1627,739,439,109,73,43,31] 18794 tree4505=true := by decide +kernel
private theorem branch4505 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16381,9397,8191,1279,127,37,19,3,7,11,13,79,157,313] [18793,2557,1627,739,439,109,73,43,31] 18794) : False := by
  apply sound C f holes4505 _ tree4505 _ _ _ st check4505
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4513 : Tree := (.move 37587 (.split 40927 (.split 81853 .stop .stop) (.move 81855 .stop)))
private def holes4513 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4513 : test f holes4513 [18793,9397,8191,1279,127,37,19,3,7,11,13,79,157,313] [16381,2557,1627,739,439,109,73,43,31] 18794 tree4513=true := by decide +kernel
private theorem branch4513 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [18793,9397,8191,1279,127,37,19,3,7,11,13,79,157,313] [16381,2557,1627,739,439,109,73,43,31] 18794) : False := by
  apply sound C f holes4513 _ tree4513 _ _ _ st check4513
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4520 : Tree := (.move 37587 (.split 40927 (.split 81853 .stop .stop) (.move 81855 .stop)))
private def holes4520 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4520 : test f holes4520 [9397,8191,1279,127,37,19,3,7,11,13,79,157,313] [18793,16381,2557,1627,739,439,109,73,43,31] 18794 tree4520=true := by decide +kernel
private theorem branch4520 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9397,8191,1279,127,37,19,3,7,11,13,79,157,313] [18793,16381,2557,1627,739,439,109,73,43,31] 18794) : False := by
  apply sound C f holes4520 _ tree4520 _ _ _ st check4520
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4530 : Tree := (.split 40927 (.split 75181 .stop .stop) .stop)
private def holes4530 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4530 : test f holes4530 [37591,16381,8191,1279,127,37,19,3,7,11,13,79,157,313] [9397,2557,1627,739,439,109,73,43,31] 37592 tree4530=true := by decide +kernel
private theorem branch4530 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [37591,16381,8191,1279,127,37,19,3,7,11,13,79,157,313] [9397,2557,1627,739,439,109,73,43,31] 37592) : False := by
  apply sound C f holes4530 _ tree4530 _ _ _ st check4530
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4535 : Tree := (.split 40927 (.split 81853 .stop .stop) (.move 81855 .stop))
private def holes4535 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4535 : test f holes4535 [16381,8191,1279,127,37,19,3,7,11,13,79,157,313] [37591,9397,2557,1627,739,439,109,73,43,31] 37592 tree4535=true := by decide +kernel
private theorem branch4535 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16381,8191,1279,127,37,19,3,7,11,13,79,157,313] [37591,9397,2557,1627,739,439,109,73,43,31] 37592) : False := by
  apply sound C f holes4535 _ tree4535 _ _ _ st check4535
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4541 : Tree := (.move 32763 (.split 37591 .stop .stop))
private def holes4541 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4541 : test f holes4541 [8191,1279,127,37,19,3,7,11,13,79,157,313] [16381,9397,2557,1627,739,439,109,73,43,31] 16382 tree4541=true := by decide +kernel
private theorem branch4541 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,1279,127,37,19,3,7,11,13,79,157,313] [16381,9397,2557,1627,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4541 _ tree4541 _ _ _ st check4541
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4546 : Tree := (.split 18793 (.move 37587 .stop) (.move 37587 .stop))
private def holes4546 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4546 : test f holes4546 [9397,1279,127,37,19,3,7,11,13,79,157,313] [8191,2557,1627,739,439,109,73,43,31] 9398 tree4546=true := by decide +kernel
private theorem branch4546 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9397,1279,127,37,19,3,7,11,13,79,157,313] [8191,2557,1627,739,439,109,73,43,31] 9398) : False := by
  apply sound C f holes4546 _ tree4546 _ _ _ st check4546
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4551 : Tree := (.move 18795 (.move 37589 .stop))
private def holes4551 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4551 : test f holes4551 [1279,127,37,19,3,7,11,13,79,157,313] [9397,8191,2557,1627,739,439,109,73,43,31] 9398 tree4551=true := by decide +kernel
private theorem branch4551 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1279,127,37,19,3,7,11,13,79,157,313] [9397,8191,2557,1627,739,439,109,73,43,31] 9398) : False := by
  apply sound C f holes4551 _ tree4551 _ _ _ st check4551
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4559 : Tree := (.split 8191 .stop (.move 16383 (.move 32765 (.move 65529 (.move 131057 .stop)))))
private def holes4559 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4559 : test f holes4559 [5077,2539,1627,127,37,19,3,7,11,13,79,157,313] [3253,1279,739,439,109,73,43,31] 5078 tree4559=true := by decide +kernel
private theorem branch4559 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [5077,2539,1627,127,37,19,3,7,11,13,79,157,313] [3253,1279,739,439,109,73,43,31] 5078) : False := by
  apply sound C f holes4559 _ tree4559 _ _ _ st check4559
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4567 : Tree := (.split 16381 (.move 32763 (.move 65525 (.move 131049 .stop))) (.move 32763 (.move 65525 .stop)))
private def holes4567 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4567 : test f holes4567 [8191,2539,1627,127,37,19,3,7,11,13,79,157,313] [5077,3253,1279,739,439,109,73,43,31] 8192 tree4567=true := by decide +kernel
private theorem branch4567 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,2539,1627,127,37,19,3,7,11,13,79,157,313] [5077,3253,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4567 _ tree4567 _ _ _ st check4567
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4575 : Tree := (.move 16383 (.move 32765 .stop))
private def holes4575 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4575 : test f holes4575 [2539,1627,127,37,19,3,7,11,13,79,157,313] [8191,5077,3253,1279,739,439,109,73,43,31] 8192 tree4575=true := by decide +kernel
private theorem branch4575 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2539,1627,127,37,19,3,7,11,13,79,157,313] [8191,5077,3253,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4575 _ tree4575 _ _ _ st check4575
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4585 : Tree := (.move 131049 (.split 131071 (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop)) (.split 262111 .stop .stop)))
private def holes4585 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4585 : test f holes4585 [8191,5119,3253,1627,127,37,19,3,7,11,13,79,157,313] [16381,2539,1279,739,439,109,73,43,31] 65525 tree4585=true := by decide +kernel
private theorem branch4585 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,5119,3253,1627,127,37,19,3,7,11,13,79,157,313] [16381,2539,1279,739,439,109,73,43,31] 65525) : False := by
  apply sound C f holes4585 _ tree4585 _ _ _ st check4585
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4596 : Tree := (.move 16383 (.move 32765 (.move 65529 .stop)))
private def holes4596 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4596 : test f holes4596 [5119,3253,1627,127,37,19,3,7,11,13,79,157,313] [8191,2539,1279,739,439,109,73,43,31] 8192 tree4596=true := by decide +kernel
private theorem branch4596 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [5119,3253,1627,127,37,19,3,7,11,13,79,157,313] [8191,2539,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4596 _ tree4596 _ _ _ st check4596
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4603 : Tree := (.move 32763 (.move 65525 (.move 131049 .stop)))
private def holes4603 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4603 : test f holes4603 [16381,10159,8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [5119,2539,1279,739,439,109,73,43,31] 16382 tree4603=true := by decide +kernel
private theorem branch4603 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16381,10159,8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [5119,2539,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4603 _ tree4603 _ _ _ st check4603
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4607 : Tree := (.move 32763 (.move 65525 (.move 131049 .stop)))
private def holes4607 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4607 : test f holes4607 [10159,8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [16381,5119,2539,1279,739,439,109,73,43,31] 16382 tree4607=true := by decide +kernel
private theorem branch4607 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [10159,8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [16381,5119,2539,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4607 _ tree4607 _ _ _ st check4607
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4613 : Tree := (.move 40959 (.move 81917 (.split 131071 .stop .stop)))
private def holes4613 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4613 : test f holes4613 [20479,16381,8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [10159,5119,2539,1279,739,439,109,73,43,31] 20480 tree4613=true := by decide +kernel
private theorem branch4613 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [20479,16381,8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [10159,5119,2539,1279,739,439,109,73,43,31] 20480) : False := by
  apply sound C f holes4613 _ tree4613 _ _ _ st check4613
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4618 : Tree := (.split 40639 (.move 81279 .stop) (.move 81279 .stop))
private def holes4618 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4618 : test f holes4618 [16381,8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [20479,10159,5119,2539,1279,739,439,109,73,43,31] 20480 tree4618=true := by decide +kernel
private theorem branch4618 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16381,8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [20479,10159,5119,2539,1279,739,439,109,73,43,31] 20480) : False := by
  apply sound C f holes4618 _ tree4618 _ _ _ st check4618
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4624 : Tree := (.move 40959 (.move 81917 .stop))
private def holes4624 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4624 : test f holes4624 [20479,8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [16381,10159,5119,2539,1279,739,439,109,73,43,31] 20480 tree4624=true := by decide +kernel
private theorem branch4624 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [20479,8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [16381,10159,5119,2539,1279,739,439,109,73,43,31] 20480) : False := by
  apply sound C f holes4624 _ tree4624 _ _ _ st check4624
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4627 : Tree := (.split 40639 (.move 81279 .stop) (.move 81279 .stop))
private def holes4627 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4627 : test f holes4627 [8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [20479,16381,10159,5119,2539,1279,739,439,109,73,43,31] 20480 tree4627=true := by decide +kernel
private theorem branch4627 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,3253,1627,127,37,19,3,7,11,13,79,157,313] [20479,16381,10159,5119,2539,1279,739,439,109,73,43,31] 20480) : False := by
  apply sound C f holes4627 _ tree4627 _ _ _ st check4627
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4633 : Tree := (.move 20319 (.move 40637 .stop))
private def holes4633 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4633 : test f holes4633 [10159,3253,1627,127,37,19,3,7,11,13,79,157,313] [8191,5119,2539,1279,739,439,109,73,43,31] 10160 tree4633=true := by decide +kernel
private theorem branch4633 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [10159,3253,1627,127,37,19,3,7,11,13,79,157,313] [8191,5119,2539,1279,739,439,109,73,43,31] 10160) : False := by
  apply sound C f holes4633 _ tree4633 _ _ _ st check4633
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4636 : Tree := (.move 20319 (.split 20479 (.move 40959 .stop) (.split 40639 .stop .stop)))
private def holes4636 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4636 : test f holes4636 [3253,1627,127,37,19,3,7,11,13,79,157,313] [10159,8191,5119,2539,1279,739,439,109,73,43,31] 10160 tree4636=true := by decide +kernel
private theorem branch4636 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3253,1627,127,37,19,3,7,11,13,79,157,313] [10159,8191,5119,2539,1279,739,439,109,73,43,31] 10160) : False := by
  apply sound C f holes4636 _ tree4636 _ _ _ st check4636
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4645 : Tree := (.split 16381 (.move 32763 (.move 65525 .stop)) (.move 32763 (.move 65525 .stop)))
private def holes4645 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4645 : test f holes4645 [8191,5119,1627,127,37,19,3,7,11,13,79,157,313] [3253,2539,1279,739,439,109,73,43,31] 8192 tree4645=true := by decide +kernel
private theorem branch4645 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,5119,1627,127,37,19,3,7,11,13,79,157,313] [3253,2539,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4645 _ tree4645 _ _ _ st check4645
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4652 : Tree := (.move 16383 (.move 32765 .stop))
private def holes4652 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4652 : test f holes4652 [5119,1627,127,37,19,3,7,11,13,79,157,313] [8191,3253,2539,1279,739,439,109,73,43,31] 8192 tree4652=true := by decide +kernel
private theorem branch4652 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [5119,1627,127,37,19,3,7,11,13,79,157,313] [8191,3253,2539,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4652 _ tree4652 _ _ _ st check4652
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4657 : Tree := (.split 16381 (.move 32763 .stop) (.move 32763 .stop))
private def holes4657 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4657 : test f holes4657 [10159,8191,1627,127,37,19,3,7,11,13,79,157,313] [5119,3253,2539,1279,739,439,109,73,43,31] 10160 tree4657=true := by decide +kernel
private theorem branch4657 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [10159,8191,1627,127,37,19,3,7,11,13,79,157,313] [5119,3253,2539,1279,739,439,109,73,43,31] 10160) : False := by
  apply sound C f holes4657 _ tree4657 _ _ _ st check4657
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4663 : Tree := (.split 20479 (.move 40959 .stop) (.split 40639 .stop .stop))
private def holes4663 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4663 : test f holes4663 [16381,8191,1627,127,37,19,3,7,11,13,79,157,313] [10159,5119,3253,2539,1279,739,439,109,73,43,31] 16382 tree4663=true := by decide +kernel
private theorem branch4663 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16381,8191,1627,127,37,19,3,7,11,13,79,157,313] [10159,5119,3253,2539,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4663 _ tree4663 _ _ _ st check4663
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4669 : Tree := (.split 20479 (.move 40959 .stop) (.split 40639 .stop .stop))
private def holes4669 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4669 : test f holes4669 [8191,1627,127,37,19,3,7,11,13,79,157,313] [16381,10159,5119,3253,2539,1279,739,439,109,73,43,31] 16382 tree4669=true := by decide +kernel
private theorem branch4669 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,1627,127,37,19,3,7,11,13,79,157,313] [16381,10159,5119,3253,2539,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4669 _ tree4669 _ _ _ st check4669
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4675 : Tree := (.split 10159 (.move 20319 .stop) (.move 20319 .stop))
private def holes4675 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4675 : test f holes4675 [1627,127,37,19,3,7,11,13,79,157,313] [8191,5119,3253,2539,1279,739,439,109,73,43,31] 8192 tree4675=true := by decide +kernel
private theorem branch4675 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1627,127,37,19,3,7,11,13,79,157,313] [8191,5119,3253,2539,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4675 _ tree4675 _ _ _ st check4675
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4687 : Tree := (.move 37587 (.move 75173 (.split 112543 .stop .stop)))
private def holes4687 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4687 : test f holes4687 [18793,16381,9397,8191,3517,1759,127,37,19,3,7,11,13,79,157,313] [1627,1279,739,439,109,73,43,31] 18794 tree4687=true := by decide +kernel
private theorem branch4687 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [18793,16381,9397,8191,3517,1759,127,37,19,3,7,11,13,79,157,313] [1627,1279,739,439,109,73,43,31] 18794) : False := by
  apply sound C f holes4687 _ tree4687 _ _ _ st check4687
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4692 : Tree := (.move 37587 (.move 75173 .stop))
private def holes4692 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4692 : test f holes4692 [16381,9397,8191,3517,1759,127,37,19,3,7,11,13,79,157,313] [18793,1627,1279,739,439,109,73,43,31] 18794 tree4692=true := by decide +kernel
private theorem branch4692 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16381,9397,8191,3517,1759,127,37,19,3,7,11,13,79,157,313] [18793,1627,1279,739,439,109,73,43,31] 18794) : False := by
  apply sound C f holes4692 _ tree4692 _ _ _ st check4692
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4695 : Tree := (.split 18793 (.move 37587 (.move 75173 .stop)) (.move 37587 (.move 75173 .stop)))
private def holes4695 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4695 : test f holes4695 [9397,8191,3517,1759,127,37,19,3,7,11,13,79,157,313] [16381,1627,1279,739,439,109,73,43,31] 16382 tree4695=true := by decide +kernel
private theorem branch4695 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9397,8191,3517,1759,127,37,19,3,7,11,13,79,157,313] [16381,1627,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4695 _ tree4695 _ _ _ st check4695
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4703 : Tree := (.move 32763 (.split 37591 (.split 75181 .stop .stop) (.move 75183 .stop)))
private def holes4703 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4703 : test f holes4703 [16381,8191,3517,1759,127,37,19,3,7,11,13,79,157,313] [9397,1627,1279,739,439,109,73,43,31] 16382 tree4703=true := by decide +kernel
private theorem branch4703 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16381,8191,3517,1759,127,37,19,3,7,11,13,79,157,313] [9397,1627,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4703 _ tree4703 _ _ _ st check4703
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4710 : Tree := (.move 32763 (.split 37591 .stop (.move 75183 .stop)))
private def holes4710 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4710 : test f holes4710 [8191,3517,1759,127,37,19,3,7,11,13,79,157,313] [16381,9397,1627,1279,739,439,109,73,43,31] 16382 tree4710=true := by decide +kernel
private theorem branch4710 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,3517,1759,127,37,19,3,7,11,13,79,157,313] [16381,9397,1627,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4710 _ tree4710 _ _ _ st check4710
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4716 : Tree := (.split 18793 (.move 37587 .stop) (.move 37587 .stop))
private def holes4716 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4716 : test f holes4716 [9397,3517,1759,127,37,19,3,7,11,13,79,157,313] [8191,1627,1279,739,439,109,73,43,31] 9398 tree4716=true := by decide +kernel
private theorem branch4716 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9397,3517,1759,127,37,19,3,7,11,13,79,157,313] [8191,1627,1279,739,439,109,73,43,31] 9398) : False := by
  apply sound C f holes4716 _ tree4716 _ _ _ st check4716
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4721 : Tree := (.move 18795 (.move 37589 .stop))
private def holes4721 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4721 : test f holes4721 [3517,1759,127,37,19,3,7,11,13,79,157,313] [9397,8191,1627,1279,739,439,109,73,43,31] 9398 tree4721=true := by decide +kernel
private theorem branch4721 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3517,1759,127,37,19,3,7,11,13,79,157,313] [9397,8191,1627,1279,739,439,109,73,43,31] 9398) : False := by
  apply sound C f holes4721 _ tree4721 _ _ _ st check4721
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4729 : Tree := (.split 18793 (.move 37587 .stop) (.move 37587 .stop))
private def holes4729 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4729 : test f holes4729 [16381,14071,9397,8191,1759,127,37,19,3,7,11,13,79,157,313] [3517,1627,1279,739,439,109,73,43,31] 16382 tree4729=true := by decide +kernel
private theorem branch4729 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16381,14071,9397,8191,1759,127,37,19,3,7,11,13,79,157,313] [3517,1627,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4729 _ tree4729 _ _ _ st check4729
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4734 : Tree := (.split 18793 (.move 37587 .stop) (.move 37587 .stop))
private def holes4734 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4734 : test f holes4734 [14071,9397,8191,1759,127,37,19,3,7,11,13,79,157,313] [16381,3517,1627,1279,739,439,109,73,43,31] 16382 tree4734=true := by decide +kernel
private theorem branch4734 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [14071,9397,8191,1759,127,37,19,3,7,11,13,79,157,313] [16381,3517,1627,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4734 _ tree4734 _ _ _ st check4734
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4740 : Tree := (.split 18793 (.move 37587 .stop) (.move 37587 .stop))
private def holes4740 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4740 : test f holes4740 [16381,9397,8191,1759,127,37,19,3,7,11,13,79,157,313] [14071,3517,1627,1279,739,439,109,73,43,31] 16382 tree4740=true := by decide +kernel
private theorem branch4740 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16381,9397,8191,1759,127,37,19,3,7,11,13,79,157,313] [14071,3517,1627,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4740 _ tree4740 _ _ _ st check4740
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4745 : Tree := (.split 18793 (.move 37587 .stop) (.move 37587 .stop))
private def holes4745 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4745 : test f holes4745 [9397,8191,1759,127,37,19,3,7,11,13,79,157,313] [16381,14071,3517,1627,1279,739,439,109,73,43,31] 16382 tree4745=true := by decide +kernel
private theorem branch4745 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9397,8191,1759,127,37,19,3,7,11,13,79,157,313] [16381,14071,3517,1627,1279,739,439,109,73,43,31] 16382) : False := by
  apply sound C f holes4745 _ tree4745 _ _ _ st check4745
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4751 : Tree := (.split 16381 (.move 32763 .stop) (.move 32763 .stop))
private def holes4751 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4751 : test f holes4751 [14071,8191,1759,127,37,19,3,7,11,13,79,157,313] [9397,3517,1627,1279,739,439,109,73,43,31] 14072 tree4751=true := by decide +kernel
private theorem branch4751 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [14071,8191,1759,127,37,19,3,7,11,13,79,157,313] [9397,3517,1627,1279,739,439,109,73,43,31] 14072) : False := by
  apply sound C f holes4751 _ tree4751 _ _ _ st check4751
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4756 : Tree := (.split 16381 (.move 32763 .stop) (.move 32763 .stop))
private def holes4756 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4756 : test f holes4756 [8191,1759,127,37,19,3,7,11,13,79,157,313] [14071,9397,3517,1627,1279,739,439,109,73,43,31] 14072 tree4756=true := by decide +kernel
private theorem branch4756 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,1759,127,37,19,3,7,11,13,79,157,313] [14071,9397,3517,1627,1279,739,439,109,73,43,31] 14072) : False := by
  apply sound C f holes4756 _ tree4756 _ _ _ st check4756
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4762 : Tree := (.split 14071 (.split 18793 .stop .stop) .stop)
private def holes4762 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4762 : test f holes4762 [9397,1759,127,37,19,3,7,11,13,79,157,313] [8191,3517,1627,1279,739,439,109,73,43,31] 9398 tree4762=true := by decide +kernel
private theorem branch4762 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9397,1759,127,37,19,3,7,11,13,79,157,313] [8191,3517,1627,1279,739,439,109,73,43,31] 9398) : False := by
  apply sound C f holes4762 _ tree4762 _ _ _ st check4762
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4767 : Tree := (.split 14071 (.move 28143 .stop) .stop)
private def holes4767 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4767 : test f holes4767 [1759,127,37,19,3,7,11,13,79,157,313] [9397,8191,3517,1627,1279,739,439,109,73,43,31] 9398 tree4767=true := by decide +kernel
private theorem branch4767 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1759,127,37,19,3,7,11,13,79,157,313] [9397,8191,3517,1627,1279,739,439,109,73,43,31] 9398) : False := by
  apply sound C f holes4767 _ tree4767 _ _ _ st check4767
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4774 : Tree := (.split 16381 (.move 32763 .stop) (.move 32763 .stop))
private def holes4774 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4774 : test f holes4774 [8191,5077,2539,127,37,19,3,7,11,13,79,157,313] [1759,1627,1279,739,439,109,73,43,31] 8192 tree4774=true := by decide +kernel
private theorem branch4774 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,5077,2539,127,37,19,3,7,11,13,79,157,313] [1759,1627,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4774 _ tree4774 _ _ _ st check4774
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4779 : Tree := (.move 16383 .stop)
private def holes4779 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4779 : test f holes4779 [5077,2539,127,37,19,3,7,11,13,79,157,313] [8191,1759,1627,1279,739,439,109,73,43,31] 8192 tree4779=true := by decide +kernel
private theorem branch4779 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [5077,2539,127,37,19,3,7,11,13,79,157,313] [8191,1759,1627,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4779 _ tree4779 _ _ _ st check4779
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4781 : Tree := (.split 8191 (.split 16381 (.move 32763 .stop) .stop) (.move 16383 .stop))
private def holes4781 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4781 : test f holes4781 [2539,127,37,19,3,7,11,13,79,157,313] [5077,1759,1627,1279,739,439,109,73,43,31] 5078 tree4781=true := by decide +kernel
private theorem branch4781 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2539,127,37,19,3,7,11,13,79,157,313] [5077,1759,1627,1279,739,439,109,73,43,31] 5078) : False := by
  apply sound C f holes4781 _ tree4781 _ _ _ st check4781
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4791 : Tree := (.split 9397 (.split 16381 .stop .stop) (.split 16381 .stop .stop))
private def holes4791 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4791 : test f holes4791 [8191,5119,127,37,19,3,7,11,13,79,157,313] [2539,1759,1627,1279,739,439,109,73,43,31] 8192 tree4791=true := by decide +kernel
private theorem branch4791 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,5119,127,37,19,3,7,11,13,79,157,313] [2539,1759,1627,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4791 _ tree4791 _ _ _ st check4791
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4798 : Tree := (.split 9397 (.split 18793 .stop .stop) (.move 18795 .stop))
private def holes4798 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4798 : test f holes4798 [5119,127,37,19,3,7,11,13,79,157,313] [8191,2539,1759,1627,1279,739,439,109,73,43,31] 8192 tree4798=true := by decide +kernel
private theorem branch4798 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [5119,127,37,19,3,7,11,13,79,157,313] [8191,2539,1759,1627,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4798 _ tree4798 _ _ _ st check4798
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4806 : Tree := (.split 9397 (.split 16381 .stop .stop) (.split 16381 .stop .stop))
private def holes4806 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4806 : test f holes4806 [8191,7039,127,37,19,3,7,11,13,79,157,313] [5119,2539,1759,1627,1279,739,439,109,73,43,31] 8192 tree4806=true := by decide +kernel
private theorem branch4806 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,7039,127,37,19,3,7,11,13,79,157,313] [5119,2539,1759,1627,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4806 _ tree4806 _ _ _ st check4806
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4813 : Tree := (.split 9397 .stop .stop)
private def holes4813 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4813 : test f holes4813 [7039,127,37,19,3,7,11,13,79,157,313] [8191,5119,2539,1759,1627,1279,739,439,109,73,43,31] 8192 tree4813=true := by decide +kernel
private theorem branch4813 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7039,127,37,19,3,7,11,13,79,157,313] [8191,5119,2539,1759,1627,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4813 _ tree4813 _ _ _ st check4813
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4818 : Tree := (.split 16381 .stop .stop)
private def holes4818 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4818 : test f holes4818 [9397,8191,127,37,19,3,7,11,13,79,157,313] [7039,5119,2539,1759,1627,1279,739,439,109,73,43,31] 9398 tree4818=true := by decide +kernel
private theorem branch4818 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [9397,8191,127,37,19,3,7,11,13,79,157,313] [7039,5119,2539,1759,1627,1279,739,439,109,73,43,31] 9398) : False := by
  apply sound C f holes4818 _ tree4818 _ _ _ st check4818
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4821 : Tree := (.split 10159 (.split 16381 .stop .stop) (.split 11839 .stop (.split 16381 .stop .stop)))
private def holes4821 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4821 : test f holes4821 [8191,127,37,19,3,7,11,13,79,157,313] [9397,7039,5119,2539,1759,1627,1279,739,439,109,73,43,31] 9398 tree4821=true := by decide +kernel
private theorem branch4821 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,127,37,19,3,7,11,13,79,157,313] [9397,7039,5119,2539,1759,1627,1279,739,439,109,73,43,31] 9398) : False := by
  apply sound C f holes4821 _ tree4821 _ _ _ st check4821
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4830 : Tree := (.split 9397 .stop .stop)
private def holes4830 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4830 : test f holes4830 [127,37,19,3,7,11,13,79,157,313] [8191,7039,5119,2539,1759,1627,1279,739,439,109,73,43,31] 8192 tree4830=true := by decide +kernel
private theorem branch4830 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [127,37,19,3,7,11,13,79,157,313] [8191,7039,5119,2539,1759,1627,1279,739,439,109,73,43,31] 8192) : False := by
  apply sound C f holes4830 _ tree4830 _ _ _ st check4830
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4418 : Tree := (.split 1279 (.split 1627 .stop (.split 2557 (.split 5113 .stop (.split 8191 .stop (.split 9397 (.split 18793 .stop (.move 37587 (.move 75173 (.split 112507 (.split 131071 .stop (.move 262143 (.hole 0))) (.split 131071 (.move 262143 (.move 524285 (.hole 1))) (.hole 2)))))) (.move 18795 (.move 37589 (.split 37591 (.split 75181 (.hole 3) (.hole 4)) (.hole 5))))))) (.move 5115 (.split 8191 (.split 9397 (.split 16381 (.split 18793 (.move 37587 (.split 40927 (.hole 6) (.hole 7))) (.hole 8)) (.split 18793 (.hole 9) (.hole 10))) (.split 16381 (.move 32763 (.split 37591 (.hole 11) (.hole 12))) (.hole 13))) (.split 9397 (.hole 14) (.hole 15)))))) (.split 1627 (.split 2539 (.split 3253 .stop (.split 5077 (.hole 16) (.split 8191 (.hole 17) (.hole 18)))) (.split 3253 (.split 5119 (.split 8191 (.split 16381 .stop (.move 32763 (.move 65525 (.hole 19)))) (.hole 20)) (.split 8191 (.split 10159 (.split 16381 (.hole 21) (.hole 22)) (.split 16381 (.split 20479 (.hole 23) (.hole 24)) (.split 20479 (.hole 25) (.hole 26)))) (.split 10159 (.hole 27) (.hole 28)))) (.split 5119 (.split 8191 (.hole 29) (.hole 30)) (.split 8191 (.split 10159 (.hole 31) (.split 16381 (.hole 32) (.hole 33))) (.hole 34))))) (.split 1759 (.split 3517 (.move 7035 (.split 8191 (.split 9397 (.split 16381 (.split 18793 (.hole 35) (.hole 36)) (.hole 37)) (.split 16381 (.hole 38) (.hole 39))) (.split 9397 (.hole 40) (.hole 41)))) (.move 7035 (.split 8191 (.split 9397 (.split 14071 (.split 16381 (.hole 42) (.hole 43)) (.split 16381 (.hole 44) (.hole 45))) (.split 14071 (.hole 46) (.hole 47))) (.split 9397 (.hole 48) (.hole 49))))) (.split 2539 (.split 5077 (.split 8191 (.hole 50) (.hole 51)) (.hole 52)) (.move 5079 (.split 5119 (.split 8191 (.hole 53) (.hole 54)) (.split 7039 (.split 8191 (.hole 55) (.hole 56)) (.split 8191 (.split 9397 (.hole 57) (.hole 58)) (.hole 59)))))))))
private def holes4418 : List (List ℕ × List ℕ × ℕ) := [([112507,9397,2557,1279,127,37,19,3,7,11,13,79,157,313],[131071,18793,8191,5113,1627,739,439,109,73,43,31],262143),([131071,9397,2557,1279,127,37,19,3,7,11,13,79,157,313],[112507,18793,8191,5113,1627,739,439,109,73,43,31],524285),([9397,2557,1279,127,37,19,3,7,11,13,79,157,313],[131071,112507,18793,8191,5113,1627,739,439,109,73,43,31],131072),([75181,37591,2557,1279,127,37,19,3,7,11,13,79,157,313],[9397,8191,5113,1627,739,439,109,73,43,31],75182),([37591,2557,1279,127,37,19,3,7,11,13,79,157,313],[75181,9397,8191,5113,1627,739,439,109,73,43,31],75182),([2557,1279,127,37,19,3,7,11,13,79,157,313],[37591,9397,8191,5113,1627,739,439,109,73,43,31],37592),([40927,18793,16381,9397,8191,1279,127,37,19,3,7,11,13,79,157,313],[2557,1627,739,439,109,73,43,31],40928),([18793,16381,9397,8191,1279,127,37,19,3,7,11,13,79,157,313],[40927,2557,1627,739,439,109,73,43,31],40928),([16381,9397,8191,1279,127,37,19,3,7,11,13,79,157,313],[18793,2557,1627,739,439,109,73,43,31],18794),([18793,9397,8191,1279,127,37,19,3,7,11,13,79,157,313],[16381,2557,1627,739,439,109,73,43,31],18794),([9397,8191,1279,127,37,19,3,7,11,13,79,157,313],[18793,16381,2557,1627,739,439,109,73,43,31],18794),([37591,16381,8191,1279,127,37,19,3,7,11,13,79,157,313],[9397,2557,1627,739,439,109,73,43,31],37592),([16381,8191,1279,127,37,19,3,7,11,13,79,157,313],[37591,9397,2557,1627,739,439,109,73,43,31],37592),([8191,1279,127,37,19,3,7,11,13,79,157,313],[16381,9397,2557,1627,739,439,109,73,43,31],16382),([9397,1279,127,37,19,3,7,11,13,79,157,313],[8191,2557,1627,739,439,109,73,43,31],9398),([1279,127,37,19,3,7,11,13,79,157,313],[9397,8191,2557,1627,739,439,109,73,43,31],9398),([5077,2539,1627,127,37,19,3,7,11,13,79,157,313],[3253,1279,739,439,109,73,43,31],5078),([8191,2539,1627,127,37,19,3,7,11,13,79,157,313],[5077,3253,1279,739,439,109,73,43,31],8192),([2539,1627,127,37,19,3,7,11,13,79,157,313],[8191,5077,3253,1279,739,439,109,73,43,31],8192),([8191,5119,3253,1627,127,37,19,3,7,11,13,79,157,313],[16381,2539,1279,739,439,109,73,43,31],65525),([5119,3253,1627,127,37,19,3,7,11,13,79,157,313],[8191,2539,1279,739,439,109,73,43,31],8192),([16381,10159,8191,3253,1627,127,37,19,3,7,11,13,79,157,313],[5119,2539,1279,739,439,109,73,43,31],16382),([10159,8191,3253,1627,127,37,19,3,7,11,13,79,157,313],[16381,5119,2539,1279,739,439,109,73,43,31],16382),([20479,16381,8191,3253,1627,127,37,19,3,7,11,13,79,157,313],[10159,5119,2539,1279,739,439,109,73,43,31],20480),([16381,8191,3253,1627,127,37,19,3,7,11,13,79,157,313],[20479,10159,5119,2539,1279,739,439,109,73,43,31],20480),([20479,8191,3253,1627,127,37,19,3,7,11,13,79,157,313],[16381,10159,5119,2539,1279,739,439,109,73,43,31],20480),([8191,3253,1627,127,37,19,3,7,11,13,79,157,313],[20479,16381,10159,5119,2539,1279,739,439,109,73,43,31],20480),([10159,3253,1627,127,37,19,3,7,11,13,79,157,313],[8191,5119,2539,1279,739,439,109,73,43,31],10160),([3253,1627,127,37,19,3,7,11,13,79,157,313],[10159,8191,5119,2539,1279,739,439,109,73,43,31],10160),([8191,5119,1627,127,37,19,3,7,11,13,79,157,313],[3253,2539,1279,739,439,109,73,43,31],8192),([5119,1627,127,37,19,3,7,11,13,79,157,313],[8191,3253,2539,1279,739,439,109,73,43,31],8192),([10159,8191,1627,127,37,19,3,7,11,13,79,157,313],[5119,3253,2539,1279,739,439,109,73,43,31],10160),([16381,8191,1627,127,37,19,3,7,11,13,79,157,313],[10159,5119,3253,2539,1279,739,439,109,73,43,31],16382),([8191,1627,127,37,19,3,7,11,13,79,157,313],[16381,10159,5119,3253,2539,1279,739,439,109,73,43,31],16382),([1627,127,37,19,3,7,11,13,79,157,313],[8191,5119,3253,2539,1279,739,439,109,73,43,31],8192),([18793,16381,9397,8191,3517,1759,127,37,19,3,7,11,13,79,157,313],[1627,1279,739,439,109,73,43,31],18794),([16381,9397,8191,3517,1759,127,37,19,3,7,11,13,79,157,313],[18793,1627,1279,739,439,109,73,43,31],18794),([9397,8191,3517,1759,127,37,19,3,7,11,13,79,157,313],[16381,1627,1279,739,439,109,73,43,31],16382),([16381,8191,3517,1759,127,37,19,3,7,11,13,79,157,313],[9397,1627,1279,739,439,109,73,43,31],16382),([8191,3517,1759,127,37,19,3,7,11,13,79,157,313],[16381,9397,1627,1279,739,439,109,73,43,31],16382),([9397,3517,1759,127,37,19,3,7,11,13,79,157,313],[8191,1627,1279,739,439,109,73,43,31],9398),([3517,1759,127,37,19,3,7,11,13,79,157,313],[9397,8191,1627,1279,739,439,109,73,43,31],9398),([16381,14071,9397,8191,1759,127,37,19,3,7,11,13,79,157,313],[3517,1627,1279,739,439,109,73,43,31],16382),([14071,9397,8191,1759,127,37,19,3,7,11,13,79,157,313],[16381,3517,1627,1279,739,439,109,73,43,31],16382),([16381,9397,8191,1759,127,37,19,3,7,11,13,79,157,313],[14071,3517,1627,1279,739,439,109,73,43,31],16382),([9397,8191,1759,127,37,19,3,7,11,13,79,157,313],[16381,14071,3517,1627,1279,739,439,109,73,43,31],16382),([14071,8191,1759,127,37,19,3,7,11,13,79,157,313],[9397,3517,1627,1279,739,439,109,73,43,31],14072),([8191,1759,127,37,19,3,7,11,13,79,157,313],[14071,9397,3517,1627,1279,739,439,109,73,43,31],14072),([9397,1759,127,37,19,3,7,11,13,79,157,313],[8191,3517,1627,1279,739,439,109,73,43,31],9398),([1759,127,37,19,3,7,11,13,79,157,313],[9397,8191,3517,1627,1279,739,439,109,73,43,31],9398),([8191,5077,2539,127,37,19,3,7,11,13,79,157,313],[1759,1627,1279,739,439,109,73,43,31],8192),([5077,2539,127,37,19,3,7,11,13,79,157,313],[8191,1759,1627,1279,739,439,109,73,43,31],8192),([2539,127,37,19,3,7,11,13,79,157,313],[5077,1759,1627,1279,739,439,109,73,43,31],5078),([8191,5119,127,37,19,3,7,11,13,79,157,313],[2539,1759,1627,1279,739,439,109,73,43,31],8192),([5119,127,37,19,3,7,11,13,79,157,313],[8191,2539,1759,1627,1279,739,439,109,73,43,31],8192),([8191,7039,127,37,19,3,7,11,13,79,157,313],[5119,2539,1759,1627,1279,739,439,109,73,43,31],8192),([7039,127,37,19,3,7,11,13,79,157,313],[8191,5119,2539,1759,1627,1279,739,439,109,73,43,31],8192),([9397,8191,127,37,19,3,7,11,13,79,157,313],[7039,5119,2539,1759,1627,1279,739,439,109,73,43,31],9398),([8191,127,37,19,3,7,11,13,79,157,313],[9397,7039,5119,2539,1759,1627,1279,739,439,109,73,43,31],9398),([127,37,19,3,7,11,13,79,157,313],[8191,7039,5119,2539,1759,1627,1279,739,439,109,73,43,31],8192)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4418 : test f holes4418 [127,37,19,3,7,11,13,79,157,313] [739,439,109,73,43,31] 740 tree4418=true := by decide +kernel
private theorem branch4418 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [127,37,19,3,7,11,13,79,157,313] [739,439,109,73,43,31] 740) : False := by
  apply sound C f holes4418 _ tree4418 _ _ _ st check4418
  intro z hz
  simp only [holes4418,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch4435 C
  · exact branch4450 C
  · exact branch4463 C
  · exact branch4476 C
  · exact branch4482 C
  · exact branch4485 C
  · exact branch4496 C
  · exact branch4503 C
  · exact branch4505 C
  · exact branch4513 C
  · exact branch4520 C
  · exact branch4530 C
  · exact branch4535 C
  · exact branch4541 C
  · exact branch4546 C
  · exact branch4551 C
  · exact branch4559 C
  · exact branch4567 C
  · exact branch4575 C
  · exact branch4585 C
  · exact branch4596 C
  · exact branch4603 C
  · exact branch4607 C
  · exact branch4613 C
  · exact branch4618 C
  · exact branch4624 C
  · exact branch4627 C
  · exact branch4633 C
  · exact branch4636 C
  · exact branch4645 C
  · exact branch4652 C
  · exact branch4657 C
  · exact branch4663 C
  · exact branch4669 C
  · exact branch4675 C
  · exact branch4687 C
  · exact branch4692 C
  · exact branch4695 C
  · exact branch4703 C
  · exact branch4710 C
  · exact branch4716 C
  · exact branch4721 C
  · exact branch4729 C
  · exact branch4734 C
  · exact branch4740 C
  · exact branch4745 C
  · exact branch4751 C
  · exact branch4756 C
  · exact branch4762 C
  · exact branch4767 C
  · exact branch4774 C
  · exact branch4779 C
  · exact branch4781 C
  · exact branch4791 C
  · exact branch4798 C
  · exact branch4806 C
  · exact branch4813 C
  · exact branch4818 C
  · exact branch4821 C
  · exact branch4830 C
private def tree4833 : Tree := (.move 255 (.split 439 (.split 877 (.split 1753 .stop .stop) (.move 1755 .stop)) (.split 739 (.move 1479 .stop) (.split 1279 .stop .stop))))
private def holes4833 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4833 : test f holes4833 [37,19,3,7,11,13,79,157,313] [127,109,73,43,31] 128 tree4833=true := by decide +kernel
private theorem branch4833 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [37,19,3,7,11,13,79,157,313] [127,109,73,43,31] 128) : False := by
  apply sound C f holes4833 _ tree4833 _ _ _ st check4833
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree4849 : Tree := (.split 127 (.split 151 .stop (.move 303 (.split 379 (.split 757 (.move 1515 (.move 3029 (.split 5503 (.split 8191 (.split 16381 (.split 24223 .stop .stop) (.split 24223 .stop .stop)) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop))))) (.move 1515 (.move 3029 (.split 5503 .stop .stop)))) (.split 607 (.split 859 (.split 1213 (.move 2427 (.move 4853 (.split 6871 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) .stop)))) (.move 2427 (.move 4853 .stop))) (.split 1213 (.split 1279 (.split 2557 (.split 5113 (.split 5503 (.split 8191 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop))) (.split 5503 (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)) (.split 8191 (.split 16381 .stop .stop) (.move 16383 .stop)))) (.move 5115 (.split 5503 (.split 8191 (.split 16381 .stop .stop) .stop) (.split 8191 (.split 16381 .stop .stop) .stop)))) (.split 2539 (.split 5077 (.split 5503 (.split 8191 .stop .stop) .stop) .stop) (.move 5079 .stop))) (.split 1279 (.split 2557 (.split 5113 (.split 5503 (.split 8191 (.split 16381 .stop .stop) .stop) (.split 8191 .stop .stop)) (.split 5503 (.split 8191 .stop .stop) (.split 8191 .stop .stop))) (.move 5115 .stop)) (.split 2539 (.split 5077 .stop .stop) (.move 5079 .stop))))) (.split 859 (.move 1719 (.move 3437 .stop)) (.split 1279 (.split 2557 (.split 5113 .stop .stop) (.move 5115 .stop)) (.split 2539 .stop .stop))))))) (.split 151 (.move 303 (.move 605 (.split 859 (.move 1719 .stop) (.split 1279 (.split 2557 .stop .stop) (.move 2559 .stop))))) (.move 303 (.split 379 (.split 757 (.move 1515 .stop) (.move 1515 .stop)) (.split 607 (.split 859 .stop (.split 1213 .stop .stop)) (.split 859 .stop .stop))))))
private def holes4849 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check4849 : test f holes4849 [43,19,3,7,11,13,79,157,313] [37,31] 87 tree4849=true := by decide +kernel
private theorem branch4849 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [43,19,3,7,11,13,79,157,313] [37,31] 87) : False := by
  apply sound C f holes4849 _ tree4849 _ _ _ st check4849
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5022 : Tree := (.move 87 (.split 109 (.split 127 (.split 151 (.move 303 (.move 605 (.move 1209 .stop))) (.move 303 (.move 605 .stop))) (.split 151 (.move 303 (.move 605 .stop)) (.move 303 .stop))) (.split 127 (.split 151 (.move 303 (.split 439 (.split 877 .stop .stop) (.move 879 .stop))) (.move 303 (.split 379 (.split 757 .stop .stop) (.split 439 .stop .stop)))) (.split 151 (.move 303 (.split 439 .stop .stop)) (.move 303 .stop)))))
private def holes5022 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5022 : test f holes5022 [19,3,7,11,13,79,157,313] [43,37,31] 44 tree5022=true := by decide +kernel
private theorem branch5022 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [19,3,7,11,13,79,157,313] [43,37,31] 44) : False := by
  apply sound C f holes5022 _ tree5022 _ _ _ st check5022
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5077 : Tree := (.split 8191 .stop (.split 12703 .stop (.split 15607 .stop (.move 31215 (.move 62429 (.move 124857 (.split 131071 (.split 249727 (.move 499455 (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop))) (.move 499455 (.split 524287 (.split 1048573 .stop .stop) (.move 1048575 .stop)))) (.split 249727 (.move 499455 .stop) (.move 499455 .stop)))))))))
private def holes5077 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5077 : test f holes5077 [5503,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [487,19] 5504 tree5077=true := by decide +kernel
private theorem branch5077 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [5503,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [487,19] 5504) : False := by
  apply sound C f holes5077 _ tree5077 _ _ _ st check5077
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5118 : Tree := (.split 262111 .stop (.move 524223 (.split 524287 (.split 699007 .stop (.split 1048447 .stop (.split 1048573 .stop (.move 2097147 (.split 4194271 (.move 8388543 (.split 11184127 (.split 16777183 (.split 22368253 (.split 33554167 (.move 67108335 .stop) (.move 67108335 .stop)) (.split 33554167 .stop .stop)) (.split 22368253 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))) (.split 16777183 (.split 17479327 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop)) (.split 17479327 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))))) (.move 8388543 (.split 11184127 (.split 16777183 (.split 22368253 (.move 44736507 .stop) .stop) (.split 22368253 .stop .stop)) (.split 16777183 (.split 17479327 (.split 33292033 .stop .stop) (.split 33292033 .stop .stop)) (.split 17479327 (.split 33292033 .stop .stop) (.split 33292033 .stop .stop)))))))))) (.split 699007 (.split 1048447 (.split 2096893 .stop (.move 4193787 (.split 4194271 (.move 8388543 (.move 16777085 (.split 22368223 (.split 33554167 (.move 67108335 (.split 127860223 (.move 255720447 .stop) (.move 255720447 .stop))) (.move 67108335 (.split 127860223 .stop .stop))) (.split 33554167 (.move 67108335 (.split 127860223 .stop .stop)) (.move 67108335 (.split 127860223 .stop .stop)))))) (.move 8388543 (.move 16777085 (.split 22368223 (.move 44736447 .stop) (.move 44736447 .stop))))))) (.move 2096895 (.move 4193789 (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 (.move 16777085 .stop)))))) (.split 1048447 (.split 2096893 (.move 4193787 (.split 4194271 (.move 8388543 (.split 11184127 (.split 22368253 .stop .stop) (.split 17479327 .stop .stop))) (.move 8388543 (.split 11184127 .stop (.split 17479327 .stop .stop))))) (.move 4193787 (.split 4194271 (.move 8388543 (.split 11184127 .stop .stop)) (.move 8388543 (.split 11184127 .stop .stop))))) (.move 2096895 (.move 4193789 (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)))))))))
private def holes5118 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5118 : test f holes5118 [249727,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16381,15607,5503,487,19] 249728 tree5118=true := by decide +kernel
private theorem branch5118 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [249727,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16381,15607,5503,487,19] 249728) : False := by
  apply sound C f holes5118 _ tree5118 _ _ _ st check5118
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5281 : Tree := (.split 22368253 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))
private def holes5281 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5281 : test f holes5281 [11184127,4194271,3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [699007,524287,249727,16381,15607,5503,487,19] 11184128 tree5281=true := by decide +kernel
private theorem branch5281 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [11184127,4194271,3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [699007,524287,249727,16381,15607,5503,487,19] 11184128) : False := by
  apply sound C f holes5281 _ tree5281 _ _ _ st check5281
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5288 : Tree := (.split 17479327 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))
private def holes5288 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5288 : test f holes5288 [4194271,3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,699007,524287,249727,16381,15607,5503,487,19] 11184128 tree5288=true := by decide +kernel
private theorem branch5288 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,699007,524287,249727,16381,15607,5503,487,19] 11184128) : False := by
  apply sound C f holes5288 _ tree5288 _ _ _ st check5288
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5297 : Tree := (.split 22368253 .stop .stop)
private def holes5297 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5297 : test f holes5297 [11184127,3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [4194271,699007,524287,249727,16381,15607,5503,487,19] 11184128 tree5297=true := by decide +kernel
private theorem branch5297 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [11184127,3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [4194271,699007,524287,249727,16381,15607,5503,487,19] 11184128) : False := by
  apply sound C f holes5297 _ tree5297 _ _ _ st check5297
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5300 : Tree := (.split 17479327 (.split 33292033 .stop .stop) (.split 33292033 .stop .stop))
private def holes5300 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5300 : test f holes5300 [3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,4194271,699007,524287,249727,16381,15607,5503,487,19] 11184128 tree5300=true := by decide +kernel
private theorem branch5300 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,4194271,699007,524287,249727,16381,15607,5503,487,19] 11184128) : False := by
  apply sound C f holes5300 _ tree5300 _ _ _ st check5300
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5309 : Tree := (.move 15857727 (.split 17479327 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop)))
private def holes5309 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5309 : test f holes5309 [7928863,4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [3995647,699007,524287,249727,16381,15607,5503,487,19] 7928864 tree5309=true := by decide +kernel
private theorem branch5309 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7928863,4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [3995647,699007,524287,249727,16381,15607,5503,487,19] 7928864) : False := by
  apply sound C f holes5309 _ tree5309 _ _ _ st check5309
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5318 : Tree := (.move 21476607 .stop)
private def holes5318 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5318 : test f holes5318 [10738303,4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [7928863,3995647,699007,524287,249727,16381,15607,5503,487,19] 10738304 tree5318=true := by decide +kernel
private theorem branch5318 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [10738303,4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [7928863,3995647,699007,524287,249727,16381,15607,5503,487,19] 10738304) : False := by
  apply sound C f holes5318 _ tree5318 _ _ _ st check5318
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5321 : Tree := (.split 22368253 .stop .stop)
private def holes5321 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5321 : test f holes5321 [11184127,4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [10738303,7928863,3995647,699007,524287,249727,16381,15607,5503,487,19] 11184128 tree5321=true := by decide +kernel
private theorem branch5321 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [11184127,4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [10738303,7928863,3995647,699007,524287,249727,16381,15607,5503,487,19] 11184128) : False := by
  apply sound C f holes5321 _ tree5321 _ _ _ st check5321
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5324 : Tree := (.split 17479327 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))
private def holes5324 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5324 : test f holes5324 [4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,10738303,7928863,3995647,699007,524287,249727,16381,15607,5503,487,19] 11184128 tree5324=true := by decide +kernel
private theorem branch5324 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,10738303,7928863,3995647,699007,524287,249727,16381,15607,5503,487,19] 11184128) : False := by
  apply sound C f holes5324 _ tree5324 _ _ _ st check5324
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5332 : Tree := (.move 15857727 .stop)
private def holes5332 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5332 : test f holes5332 [7928863,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [4194271,3995647,699007,524287,249727,16381,15607,5503,487,19] 7928864 tree5332=true := by decide +kernel
private theorem branch5332 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7928863,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [4194271,3995647,699007,524287,249727,16381,15607,5503,487,19] 7928864) : False := by
  apply sound C f holes5332 _ tree5332 _ _ _ st check5332
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5335 : Tree := (.move 21476607 .stop)
private def holes5335 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5335 : test f holes5335 [10738303,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [7928863,4194271,3995647,699007,524287,249727,16381,15607,5503,487,19] 10738304 tree5335=true := by decide +kernel
private theorem branch5335 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [10738303,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [7928863,4194271,3995647,699007,524287,249727,16381,15607,5503,487,19] 10738304) : False := by
  apply sound C f holes5335 _ tree5335 _ _ _ st check5335
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5337 : Tree := (.split 11184127 (.split 22368253 .stop .stop) (.split 17479327 .stop .stop))
private def holes5337 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5337 : test f holes5337 [524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [10738303,7928863,4194271,3995647,699007,524287,249727,16381,15607,5503,487,19] 10738304 tree5337=true := by decide +kernel
private theorem branch5337 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [10738303,7928863,4194271,3995647,699007,524287,249727,16381,15607,5503,487,19] 10738304) : False := by
  apply sound C f holes5337 _ tree5337 _ _ _ st check5337
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5367 : Tree := (.split 2147483647 (.split 2727528871 (.move 5455057743 (.move 10910115485 .stop)) (.move 5455057743 (.move 10910115485 .stop))) (.split 2727528871 (.move 5455057743 .stop) (.move 5455057743 .stop)))
private def holes5367 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5367 : test f holes5367 [2147477503,7928863,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [90166183,67108351,17479327,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 2147477504 tree5367=true := by decide +kernel
private theorem branch5367 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [2147477503,7928863,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [90166183,67108351,17479327,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 2147477504) : False := by
  apply sound C f holes5367 _ tree5367 _ _ _ st check5367
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5380 : Tree := (.split 2147483647 (.split 2727528871 (.move 5455057743 .stop) (.move 5455057743 .stop)) (.split 2727528871 (.move 5455057743 .stop) (.move 5455057743 .stop)))
private def holes5380 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5380 : test f holes5380 [7928863,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [2147477503,90166183,67108351,17479327,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 2147477504 tree5380=true := by decide +kernel
private theorem branch5380 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7928863,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [2147477503,90166183,67108351,17479327,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 2147477504) : False := by
  apply sound C f holes5380 _ tree5380 _ _ _ st check5380
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5394 : Tree := (.move 66584067 (.move 133168133 (.move 266336265 (.move 532672529 (.move 1065345057 (.move 2130690113 .stop))))))
private def holes5394 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5394 : test f holes5394 [33292033,10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 33292034 tree5394=true := by decide +kernel
private theorem branch5394 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33292033,10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 33292034) : False := by
  apply sound C f holes5394 _ tree5394 _ _ _ st check5394
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5405 : Tree := (.move 412999935 (.split 536866807 (.move 1073733615 .stop) (.move 1073733615 .stop)))
private def holes5405 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5405 : test f holes5405 [206499967,67108351,10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [33292033,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 206499968 tree5405=true := by decide +kernel
private theorem branch5405 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [206499967,67108351,10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [33292033,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 206499968) : False := by
  apply sound C f holes5405 _ tree5405 _ _ _ st check5405
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5411 : Tree := (.move 412999935 (.split 536866807 (.move 1073733615 .stop) (.move 1073733615 .stop)))
private def holes5411 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5411 : test f holes5411 [67108351,10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [206499967,33292033,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 206499968 tree5411=true := by decide +kernel
private theorem branch5411 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [67108351,10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [206499967,33292033,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 206499968) : False := by
  apply sound C f holes5411 _ tree5411 _ _ _ st check5411
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5417 : Tree := (.move 134216703 (.split 206499967 (.move 412999935 (.move 825999869 .stop)) (.move 412999935 (.move 825999869 .stop))))
private def holes5417 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5417 : test f holes5417 [10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [67108351,33292033,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352 tree5417=true := by decide +kernel
private theorem branch5417 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [67108351,33292033,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352) : False := by
  apply sound C f holes5417 _ tree5417 _ _ _ st check5417
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5432 : Tree := (.split 511442941 (.split 536866807 (.move 1073733615 .stop) (.move 1073733615 .stop)) (.split 536866807 (.move 1073733615 .stop) (.move 1073733615 .stop)))
private def holes5432 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5432 : test f holes5432 [255721471,67108351,11184127,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [22368253,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 255721472 tree5432=true := by decide +kernel
private theorem branch5432 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [255721471,67108351,11184127,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [22368253,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 255721472) : False := by
  apply sound C f holes5432 _ tree5432 _ _ _ st check5432
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5443 : Tree := (.move 511442943 (.split 536866807 (.split 1022757121 .stop .stop) (.split 1022757121 .stop .stop)))
private def holes5443 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5443 : test f holes5443 [67108351,11184127,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [255721471,22368253,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 255721472 tree5443=true := by decide +kernel
private theorem branch5443 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [67108351,11184127,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [255721471,22368253,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 255721472) : False := by
  apply sound C f holes5443 _ tree5443 _ _ _ st check5443
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5451 : Tree := (.move 134216703 (.split 255721471 (.split 511442941 .stop .stop) (.move 511442943 .stop)))
private def holes5451 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5451 : test f holes5451 [11184127,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [67108351,22368253,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352 tree5451=true := by decide +kernel
private theorem branch5451 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [11184127,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [67108351,22368253,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352) : False := by
  apply sound C f holes5451 _ tree5451 _ _ _ st check5451
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5460 : Tree := (.move 66584067 (.move 133168133 (.split 255721471 (.split 511442941 .stop .stop) (.move 511442943 .stop))))
private def holes5460 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5460 : test f holes5460 [33292033,17479327,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 33292034 tree5460=true := by decide +kernel
private theorem branch5460 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33292033,17479327,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 33292034) : False := by
  apply sound C f holes5460 _ tree5460 _ _ _ st check5460
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5470 : Tree := (.move 134216703 (.split 255721471 (.split 511442941 .stop .stop) (.move 511442943 .stop)))
private def holes5470 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5470 : test f holes5470 [67108351,17479327,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [33292033,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352 tree5470=true := by decide +kernel
private theorem branch5470 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [67108351,17479327,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [33292033,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352) : False := by
  apply sound C f holes5470 _ tree5470 _ _ _ st check5470
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5477 : Tree := (.move 134216703 (.split 255721471 .stop .stop))
private def holes5477 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5477 : test f holes5477 [17479327,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [67108351,33292033,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352 tree5477=true := by decide +kernel
private theorem branch5477 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [17479327,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [67108351,33292033,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352) : False := by
  apply sound C f holes5477 _ tree5477 _ _ _ st check5477
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5482 : Tree := (.move 66584067 (.split 90166183 (.move 180332367 .stop) (.move 180332367 .stop)))
private def holes5482 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5482 : test f holes5482 [33292033,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [17479327,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 33292034 tree5482=true := by decide +kernel
private theorem branch5482 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [33292033,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [17479327,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 33292034) : False := by
  apply sound C f holes5482 _ tree5482 _ _ _ st check5482
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5490 : Tree := (.split 90166183 (.move 180332367 .stop) (.move 180332367 .stop))
private def holes5490 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5490 : test f holes5490 [67108351,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [33292033,17479327,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352 tree5490=true := by decide +kernel
private theorem branch5490 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [67108351,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [33292033,17479327,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352) : False := by
  apply sound C f holes5490 _ tree5490 _ _ _ st check5490
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5495 : Tree := (.split 90166183 (.move 180332367 .stop) (.move 180332367 .stop))
private def holes5495 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5495 : test f holes5495 [1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [67108351,33292033,17479327,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352 tree5495=true := by decide +kernel
private theorem branch5495 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [67108351,33292033,17479327,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19] 67108352) : False := by
  apply sound C f holes5495 _ tree5495 _ _ _ st check5495
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5507 : Tree := (.split 33554167 (.move 67108335 .stop) (.move 67108335 .stop))
private def holes5507 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5507 : test f holes5507 [22368253,16777183,11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [1048573,699007,524221,249727,16381,15607,5503,487,19] 22368254 tree5507=true := by decide +kernel
private theorem branch5507 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [22368253,16777183,11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [1048573,699007,524221,249727,16381,15607,5503,487,19] 22368254) : False := by
  apply sound C f holes5507 _ tree5507 _ _ _ st check5507
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5512 : Tree := (.split 33554167 (.move 67108335 .stop) (.move 67108335 .stop))
private def holes5512 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5512 : test f holes5512 [16777183,11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [22368253,1048573,699007,524221,249727,16381,15607,5503,487,19] 22368254 tree5512=true := by decide +kernel
private theorem branch5512 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [22368253,1048573,699007,524221,249727,16381,15607,5503,487,19] 22368254) : False := by
  apply sound C f holes5512 _ tree5512 _ _ _ st check5512
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5518 : Tree := (.split 33554167 (.move 67108335 .stop) (.move 67108335 .stop))
private def holes5518 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5518 : test f holes5518 [22368253,11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,1048573,699007,524221,249727,16381,15607,5503,487,19] 22368254 tree5518=true := by decide +kernel
private theorem branch5518 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [22368253,11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,1048573,699007,524221,249727,16381,15607,5503,487,19] 22368254) : False := by
  apply sound C f holes5518 _ tree5518 _ _ _ st check5518
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5523 : Tree := (.split 33554167 (.move 67108335 .stop) .stop)
private def holes5523 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5523 : test f holes5523 [11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [22368253,16777183,1048573,699007,524221,249727,16381,15607,5503,487,19] 22368254 tree5523=true := by decide +kernel
private theorem branch5523 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [22368253,16777183,1048573,699007,524221,249727,16381,15607,5503,487,19] 22368254) : False := by
  apply sound C f holes5523 _ tree5523 _ _ _ st check5523
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5529 : Tree := (.split 33554167 (.move 67108335 .stop) .stop)
private def holes5529 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5529 : test f holes5529 [17479327,16777183,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,1048573,699007,524221,249727,16381,15607,5503,487,19] 17479328 tree5529=true := by decide +kernel
private theorem branch5529 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [17479327,16777183,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,1048573,699007,524221,249727,16381,15607,5503,487,19] 17479328) : False := by
  apply sound C f holes5529 _ tree5529 _ _ _ st check5529
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5533 : Tree := (.split 33554167 (.move 67108335 .stop) (.move 67108335 .stop))
private def holes5533 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5533 : test f holes5533 [16777183,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [17479327,11184127,1048573,699007,524221,249727,16381,15607,5503,487,19] 17479328 tree5533=true := by decide +kernel
private theorem branch5533 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [17479327,11184127,1048573,699007,524221,249727,16381,15607,5503,487,19] 17479328) : False := by
  apply sound C f holes5533 _ tree5533 _ _ _ st check5533
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5538 : Tree := (.split 17479327 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))
private def holes5538 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5538 : test f holes5538 [4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,11184127,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5538=true := by decide +kernel
private theorem branch5538 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,11184127,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5538 _ tree5538 _ _ _ st check5538
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5548 : Tree := (.split 22368253 (.move 44736507 .stop) (.move 44736507 .stop))
private def holes5548 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5548 : test f holes5548 [16777183,11184127,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [4194271,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5548=true := by decide +kernel
private theorem branch5548 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,11184127,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [4194271,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5548 _ tree5548 _ _ _ st check5548
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5553 : Tree := (.split 22368253 (.move 44736507 .stop) .stop)
private def holes5553 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5553 : test f holes5553 [11184127,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,4194271,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5553=true := by decide +kernel
private theorem branch5553 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [11184127,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,4194271,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5553 _ tree5553 _ _ _ st check5553
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5558 : Tree := (.split 17479327 (.split 33292033 .stop .stop) (.split 33292033 .stop .stop))
private def holes5558 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5558 : test f holes5558 [16777183,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,4194271,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5558=true := by decide +kernel
private theorem branch5558 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,4194271,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5558 _ tree5558 _ _ _ st check5558
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5565 : Tree := (.split 17479327 (.split 33292033 .stop .stop) (.split 33292033 .stop .stop))
private def holes5565 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5565 : test f holes5565 [3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,11184127,4194271,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5565=true := by decide +kernel
private theorem branch5565 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,11184127,4194271,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5565 _ tree5565 _ _ _ st check5565
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5576 : Tree := (.split 17479327 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))
private def holes5576 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5576 : test f holes5576 [16777183,7928863,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5576=true := by decide +kernel
private theorem branch5576 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,7928863,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5576 _ tree5576 _ _ _ st check5576
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5583 : Tree := (.split 17479327 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))
private def holes5583 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5583 : test f holes5583 [7928863,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5583=true := by decide +kernel
private theorem branch5583 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7928863,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5583 _ tree5583 _ _ _ st check5583
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5591 : Tree := (.split 16777183 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))
private def holes5591 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5591 : test f holes5591 [10738303,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 10738304 tree5591=true := by decide +kernel
private theorem branch5591 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [10738303,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 10738304) : False := by
  apply sound C f holes5591 _ tree5591 _ _ _ st check5591
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5600 : Tree := (.split 22368253 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))
private def holes5600 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5600 : test f holes5600 [16777183,11184127,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5600=true := by decide +kernel
private theorem branch5600 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,11184127,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5600 _ tree5600 _ _ _ st check5600
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5607 : Tree := (.split 22368253 (.split 33554167 .stop .stop) .stop)
private def holes5607 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5607 : test f holes5607 [11184127,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5607=true := by decide +kernel
private theorem branch5607 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [11184127,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5607 _ tree5607 _ _ _ st check5607
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5613 : Tree := (.split 17479327 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))
private def holes5613 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5613 : test f holes5613 [16777183,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5613=true := by decide +kernel
private theorem branch5613 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [16777183,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5613 _ tree5613 _ _ _ st check5613
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5620 : Tree := (.split 17479327 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop))
private def holes5620 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5620 : test f holes5620 [4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,11184127,10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184 tree5620=true := by decide +kernel
private theorem branch5620 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [16777183,11184127,10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 16777184) : False := by
  apply sound C f holes5620 _ tree5620 _ _ _ st check5620
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5628 : Tree := (.move 15857727 (.split 16777183 (.split 17479327 .stop (.move 34958655 .stop)) .stop))
private def holes5628 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5628 : test f holes5628 [7928863,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 7928864 tree5628=true := by decide +kernel
private theorem branch5628 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [7928863,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 7928864) : False := by
  apply sound C f holes5628 _ tree5628 _ _ _ st check5628
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5636 : Tree := (.split 16777183 (.split 33292033 .stop .stop) .stop)
private def holes5636 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5636 : test f holes5636 [10738303,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [7928863,4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 10738304 tree5636=true := by decide +kernel
private theorem branch5636 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [10738303,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [7928863,4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 10738304) : False := by
  apply sound C f holes5636 _ tree5636 _ _ _ st check5636
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5642 : Tree := (.split 16777183 (.split 22368253 .stop .stop) .stop)
private def holes5642 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5642 : test f holes5642 [11184127,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [10738303,7928863,4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 11184128 tree5642=true := by decide +kernel
private theorem branch5642 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [11184127,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [10738303,7928863,4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 11184128) : False := by
  apply sound C f holes5642 _ tree5642 _ _ _ st check5642
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5647 : Tree := (.split 16777183 (.split 17479327 .stop (.split 33292033 .stop .stop)) .stop)
private def holes5647 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5647 : test f holes5647 [524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,10738303,7928863,4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 11184128 tree5647=true := by decide +kernel
private theorem branch5647 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [11184127,10738303,7928863,4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19] 11184128) : False := by
  apply sound C f holes5647 _ tree5647 _ _ _ st check5647
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5658 : Tree := (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 (.move 16777085 .stop)))
private def holes5658 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5658 : test f holes5658 [3995647,699007,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [524287,524221,249727,16381,15607,5503,487,19] 3995648 tree5658=true := by decide +kernel
private theorem branch5658 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3995647,699007,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [524287,524221,249727,16381,15607,5503,487,19] 3995648) : False := by
  apply sound C f holes5658 _ tree5658 _ _ _ st check5658
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5665 : Tree := (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 (.move 16777085 .stop)))
private def holes5665 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5665 : test f holes5665 [699007,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [3995647,524287,524221,249727,16381,15607,5503,487,19] 3995648 tree5665=true := by decide +kernel
private theorem branch5665 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [699007,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [3995647,524287,524221,249727,16381,15607,5503,487,19] 3995648) : False := by
  apply sound C f holes5665 _ tree5665 _ _ _ st check5665
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5675 : Tree := (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop))
private def holes5675 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5675 : test f holes5675 [3995647,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [699007,524287,524221,249727,16381,15607,5503,487,19] 3995648 tree5675=true := by decide +kernel
private theorem branch5675 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3995647,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [699007,524287,524221,249727,16381,15607,5503,487,19] 3995648) : False := by
  apply sound C f holes5675 _ tree5675 _ _ _ st check5675
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5680 : Tree := (.split 4194271 (.split 7928863 .stop .stop) (.split 7928863 .stop .stop))
private def holes5680 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5680 : test f holes5680 [262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [3995647,699007,524287,524221,249727,16381,15607,5503,487,19] 3995648 tree5680=true := by decide +kernel
private theorem branch5680 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [3995647,699007,524287,524221,249727,16381,15607,5503,487,19] 3995648) : False := by
  apply sound C f holes5680 _ tree5680 _ _ _ st check5680
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5270 : Tree := (.split 524221 (.split 524287 .stop (.split 699007 .stop (.move 1398015 (.move 2796029 (.split 3995647 (.split 4194271 (.move 8388543 (.split 11184127 (.hole 0) (.hole 1))) (.move 8388543 (.split 11184127 (.hole 2) (.hole 3)))) (.split 4194271 (.split 7928863 (.hole 4) (.split 10738303 (.hole 5) (.split 11184127 (.hole 6) (.hole 7)))) (.split 7928863 (.hole 8) (.split 10738303 (.hole 9) (.hole 10))))))))) (.split 524287 (.split 699007 .stop (.split 1048573 (.move 2097147 (.split 3995647 .stop (.split 4194271 .stop (.split 7928863 (.move 15857727 (.split 17479327 .stop (.move 34958655 (.split 67108351 .stop (.split 90166183 .stop (.move 180332367 (.move 360664733 (.move 721329465 (.move 1442658929 (.split 2147477503 (.hole 11) (.hole 12))))))))))) (.split 10738303 (.move 21476607 (.split 33292033 (.hole 13) (.move 66584067 (.split 67108351 (.move 134216703 (.split 206499967 (.hole 14) (.hole 15))) (.hole 16))))) (.split 11184127 (.split 22368253 .stop (.move 44736507 (.split 67108351 (.move 134216703 (.split 255721471 (.hole 17) (.hole 18))) (.hole 19)))) (.split 17479327 (.split 33292033 (.hole 20) (.move 66584067 (.split 67108351 (.hole 21) (.hole 22)))) (.split 33292033 (.hole 23) (.move 66584067 (.split 67108351 (.hole 24) (.hole 25))))))))))) (.move 2097147 (.split 3995647 (.split 4194271 (.move 8388543 (.split 11184127 (.split 16777183 (.split 22368253 (.hole 26) (.hole 27)) (.split 22368253 (.hole 28) (.hole 29))) (.split 16777183 (.split 17479327 (.hole 30) (.hole 31)) (.hole 32)))) (.move 8388543 (.split 11184127 (.split 16777183 (.hole 33) (.hole 34)) (.split 16777183 (.hole 35) (.hole 36))))) (.split 4194271 (.split 7928863 (.move 15857727 (.split 16777183 (.hole 37) (.hole 38))) (.split 10738303 (.hole 39) (.split 11184127 (.split 16777183 (.hole 40) (.hole 41)) (.split 16777183 (.hole 42) (.hole 43))))) (.split 7928863 (.hole 44) (.split 10738303 (.hole 45) (.split 11184127 (.hole 46) (.hole 47))))))))) (.split 699007 (.move 1398015 (.move 2796029 (.split 3995647 (.hole 48) (.hole 49)))) (.move 1398015 (.move 2796029 (.split 3995647 (.hole 50) (.hole 51)))))))
private def holes5270 : List (List ℕ × List ℕ × ℕ) := [([11184127,4194271,3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[699007,524287,249727,16381,15607,5503,487,19],11184128),([4194271,3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[11184127,699007,524287,249727,16381,15607,5503,487,19],11184128),([11184127,3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[4194271,699007,524287,249727,16381,15607,5503,487,19],11184128),([3995647,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[11184127,4194271,699007,524287,249727,16381,15607,5503,487,19],11184128),([7928863,4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[3995647,699007,524287,249727,16381,15607,5503,487,19],7928864),([10738303,4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[7928863,3995647,699007,524287,249727,16381,15607,5503,487,19],10738304),([11184127,4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[10738303,7928863,3995647,699007,524287,249727,16381,15607,5503,487,19],11184128),([4194271,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[11184127,10738303,7928863,3995647,699007,524287,249727,16381,15607,5503,487,19],11184128),([7928863,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[4194271,3995647,699007,524287,249727,16381,15607,5503,487,19],7928864),([10738303,524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[7928863,4194271,3995647,699007,524287,249727,16381,15607,5503,487,19],10738304),([524221,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[10738303,7928863,4194271,3995647,699007,524287,249727,16381,15607,5503,487,19],10738304),([2147477503,7928863,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[90166183,67108351,17479327,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],2147477504),([7928863,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[2147477503,90166183,67108351,17479327,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],2147477504),([33292033,10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],33292034),([206499967,67108351,10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[33292033,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],206499968),([67108351,10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[206499967,33292033,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],206499968),([10738303,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[67108351,33292033,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],67108352),([255721471,67108351,11184127,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[22368253,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],255721472),([67108351,11184127,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[255721471,22368253,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],255721472),([11184127,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[67108351,22368253,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],67108352),([33292033,17479327,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],33292034),([67108351,17479327,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[33292033,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],67108352),([17479327,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[67108351,33292033,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],67108352),([33292033,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[17479327,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],33292034),([67108351,1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[33292033,17479327,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],67108352),([1048573,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[67108351,33292033,17479327,11184127,10738303,7928863,4194271,3995647,699007,524221,249727,16381,15607,5503,487,19],67108352),([22368253,16777183,11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[1048573,699007,524221,249727,16381,15607,5503,487,19],22368254),([16777183,11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[22368253,1048573,699007,524221,249727,16381,15607,5503,487,19],22368254),([22368253,11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[16777183,1048573,699007,524221,249727,16381,15607,5503,487,19],22368254),([11184127,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[22368253,16777183,1048573,699007,524221,249727,16381,15607,5503,487,19],22368254),([17479327,16777183,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[11184127,1048573,699007,524221,249727,16381,15607,5503,487,19],17479328),([16777183,4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[17479327,11184127,1048573,699007,524221,249727,16381,15607,5503,487,19],17479328),([4194271,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[16777183,11184127,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([16777183,11184127,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[4194271,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([11184127,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[16777183,4194271,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([16777183,3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[11184127,4194271,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([3995647,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[16777183,11184127,4194271,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([16777183,7928863,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([7928863,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[16777183,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([10738303,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],10738304),([16777183,11184127,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([11184127,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[16777183,10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([16777183,4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[11184127,10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([4194271,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[16777183,11184127,10738303,7928863,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],16777184),([7928863,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],7928864),([10738303,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[7928863,4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],10738304),([11184127,524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[10738303,7928863,4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],11184128),([524287,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[11184127,10738303,7928863,4194271,3995647,1048573,699007,524221,249727,16381,15607,5503,487,19],11184128),([3995647,699007,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[524287,524221,249727,16381,15607,5503,487,19],3995648),([699007,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[3995647,524287,524221,249727,16381,15607,5503,487,19],3995648),([3995647,262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[699007,524287,524221,249727,16381,15607,5503,487,19],3995648),([262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[3995647,699007,524287,524221,249727,16381,15607,5503,487,19],3995648)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5270 : test f holes5270 [262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [249727,16381,15607,5503,487,19] 262112 tree5270=true := by decide +kernel
private theorem branch5270 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [249727,16381,15607,5503,487,19] 262112) : False := by
  apply sound C f holes5270 _ tree5270 _ _ _ st check5270
  intro z hz
  simp only [holes5270,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch5281 C
  · exact branch5288 C
  · exact branch5297 C
  · exact branch5300 C
  · exact branch5309 C
  · exact branch5318 C
  · exact branch5321 C
  · exact branch5324 C
  · exact branch5332 C
  · exact branch5335 C
  · exact branch5337 C
  · exact branch5367 C
  · exact branch5380 C
  · exact branch5394 C
  · exact branch5405 C
  · exact branch5411 C
  · exact branch5417 C
  · exact branch5432 C
  · exact branch5443 C
  · exact branch5451 C
  · exact branch5460 C
  · exact branch5470 C
  · exact branch5477 C
  · exact branch5482 C
  · exact branch5490 C
  · exact branch5495 C
  · exact branch5507 C
  · exact branch5512 C
  · exact branch5518 C
  · exact branch5523 C
  · exact branch5529 C
  · exact branch5533 C
  · exact branch5538 C
  · exact branch5548 C
  · exact branch5553 C
  · exact branch5558 C
  · exact branch5565 C
  · exact branch5576 C
  · exact branch5583 C
  · exact branch5591 C
  · exact branch5600 C
  · exact branch5607 C
  · exact branch5613 C
  · exact branch5620 C
  · exact branch5628 C
  · exact branch5636 C
  · exact branch5642 C
  · exact branch5647 C
  · exact branch5658 C
  · exact branch5665 C
  · exact branch5675 C
  · exact branch5680 C
private def tree5687 : Tree := (.move 524223 (.split 524287 (.split 699007 (.split 1048447 (.split 1048573 (.split 2096893 (.split 3995647 (.split 4194271 (.move 8388543 (.move 16777085 (.split 22368223 (.split 33554167 .stop .stop) (.split 33554167 .stop .stop)))) (.move 8388543 (.move 16777085 (.split 22368223 .stop .stop)))) (.split 4194271 (.move 8388543 (.move 16777085 (.split 22368223 .stop .stop))) (.move 8388543 (.move 16777085 .stop)))) (.split 3995647 (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 (.move 16777085 .stop))) (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 (.move 16777085 .stop))))) (.split 2096893 (.split 3995647 (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 (.move 16777085 .stop))) (.split 4194271 (.move 8388543 (.move 16777085 .stop)) (.move 8388543 .stop))) (.split 3995647 (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)) (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop))))) (.split 1048573 (.move 2097147 (.split 3995647 (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)) (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)))) (.move 2097147 (.split 3995647 (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)) (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)))))) (.split 1048447 (.split 1048573 (.split 2096893 (.split 3995647 (.split 4194271 (.move 8388543 (.split 11184127 .stop .stop)) (.move 8388543 .stop)) (.split 4194271 (.split 7928863 .stop .stop) (.split 7928863 .stop .stop))) (.split 3995647 (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)) (.split 4194271 (.split 7928863 .stop .stop) (.split 7928863 .stop .stop)))) (.split 2096893 (.split 3995647 (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)) (.split 4194271 (.split 7928863 .stop .stop) (.split 7928863 .stop .stop))) (.split 3995647 (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)) (.split 4194271 (.split 7928863 .stop .stop) (.split 7928863 .stop .stop))))) (.split 1048573 (.move 2097147 (.split 3995647 (.split 4194271 (.move 8388543 .stop) (.move 8388543 .stop)) (.split 4194271 (.split 7928863 .stop .stop) (.split 7928863 .stop .stop)))) (.move 2097147 (.split 3995647 .stop .stop))))) (.split 699007 (.split 1048447 (.split 2096893 (.split 3995647 .stop .stop) (.split 3995647 .stop .stop)) (.move 2096895 (.split 3995647 .stop .stop))) (.split 1048447 (.split 2096893 (.split 3995647 .stop .stop) (.split 3995647 .stop .stop)) (.move 2096895 (.split 3995647 .stop .stop))))))
private def holes5687 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5687 : test f holes5687 [131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [262111,249727,16381,15607,5503,487,19] 262112 tree5687=true := by decide +kernel
private theorem branch5687 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [262111,249727,16381,15607,5503,487,19] 262112) : False := by
  apply sound C f holes5687 _ tree5687 _ _ _ st check5687
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree5886 : Tree := (.split 249727 (.split 262111 (.split 524221 (.split 524287 (.split 699007 (.split 1048573 (.move 2097147 (.move 4194293 (.move 8388585 (.move 16777169 (.split 22368223 (.move 44736447 .stop) (.move 44736447 .stop)))))) (.move 2097147 (.move 4194293 (.move 8388585 (.move 16777169 .stop))))) (.split 1048573 (.move 2097147 (.move 4194293 (.move 8388585 (.split 11184127 .stop .stop)))) (.move 2097147 (.move 4194293 (.move 8388585 .stop))))) (.split 699007 (.move 1398015 (.move 2796029 (.move 5592057 .stop))) (.move 1398015 (.move 2796029 (.move 5592057 .stop))))) (.split 524287 (.split 699007 (.split 1048573 (.move 2097147 (.move 4194293 (.move 8388585 .stop))) (.move 2097147 (.move 4194293 (.move 8388585 .stop)))) (.split 1048573 (.move 2097147 (.move 4194293 (.move 8388585 .stop))) (.move 2097147 (.move 4194293 .stop)))) (.split 699007 (.move 1398015 (.move 2796029 .stop)) (.move 1398015 (.move 2796029 .stop))))) (.move 524223 (.split 524287 (.split 699007 (.split 1048447 (.split 1048573 (.split 2096893 (.move 4193787 .stop) (.move 4193787 .stop)) (.split 2096893 (.move 4193787 .stop) (.move 4193787 .stop))) (.split 1048573 (.move 2097147 (.move 4194293 .stop)) (.move 2097147 .stop))) (.split 1048447 (.split 1048573 (.split 2096893 (.move 4193787 .stop) (.move 4193787 .stop)) (.split 2096893 (.move 4193787 .stop) (.move 4193787 .stop))) (.split 1048573 (.move 2097147 (.move 4194293 .stop)) (.move 2097147 .stop)))) (.split 699007 (.split 1048447 (.split 2096893 .stop .stop) (.move 2096895 .stop)) (.split 1048447 (.split 2096893 .stop .stop) (.move 2096895 .stop)))))) (.split 262111 (.split 524221 (.split 524287 (.split 699007 (.split 1048573 (.move 2097147 (.split 3995647 .stop .stop)) (.move 2097147 (.split 3995647 .stop .stop))) (.split 1048573 (.move 2097147 (.split 3995647 .stop .stop)) (.move 2097147 (.split 3995647 .stop .stop)))) (.split 699007 (.move 1398015 (.move 2796029 .stop)) (.move 1398015 (.move 2796029 .stop)))) (.split 524287 (.split 699007 (.split 1048573 (.move 2097147 (.split 3995647 .stop .stop)) (.move 2097147 .stop)) (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop))) (.split 699007 (.move 1398015 .stop) (.move 1398015 .stop)))) (.move 524223 (.split 524287 (.split 699007 (.split 1048447 (.split 1048573 (.split 2096893 .stop .stop) (.split 2096893 .stop .stop)) (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop))) (.split 1048447 (.split 1048573 (.split 2096893 .stop .stop) (.split 2096893 .stop .stop)) (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop)))) (.split 699007 (.split 1048447 .stop .stop) (.split 1048447 .stop .stop))))))
private def holes5886 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check5886 : test f holes5886 [12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [131071,16381,15607,5503,487,19] 131072 tree5886=true := by decide +kernel
private theorem branch5886 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [131071,16381,15607,5503,487,19] 131072) : False := by
  apply sound C f holes5886 _ tree5886 _ _ _ st check5886
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree6089 : Tree := (.split 16381 .stop (.move 32763 (.split 34141 .stop (.move 68283 (.split 131071 (.split 262111 (.split 499423 (.split 524221 (.split 524287 (.split 699007 (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop)) (.split 1048573 (.split 1613407 .stop (.move 3226815 .stop)) (.split 1613407 .stop .stop))) (.split 699007 (.move 1398015 .stop) (.move 1398015 .stop))) (.split 524287 (.split 699007 (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop)) (.split 1048573 (.split 1613407 .stop .stop) (.split 1613407 .stop .stop))) (.split 699007 (.move 1398015 .stop) (.move 1398015 .stop)))) (.split 524221 (.split 524287 (.split 699007 (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop)) (.split 1048573 (.split 1613407 .stop .stop) (.split 1613407 .stop .stop))) (.split 699007 (.move 1398015 .stop) (.move 1398015 .stop))) (.split 524287 (.split 699007 (.split 1048573 (.move 2097147 .stop) (.move 2097147 .stop)) (.split 1048573 (.split 1613407 .stop .stop) (.split 1613407 .stop .stop))) (.split 699007 (.move 1398015 .stop) (.move 1398015 .stop))))) (.split 499423 (.split 524287 (.split 699007 (.split 1048447 (.split 1048573 (.split 2096893 .stop .stop) (.split 2096893 .stop .stop)) .stop) (.split 1048447 (.split 1048573 (.split 1613407 .stop .stop) (.split 1613407 .stop .stop)) .stop)) (.split 699007 (.split 1048447 .stop .stop) (.split 1048447 .stop .stop))) (.split 524287 (.split 699007 (.split 1048447 .stop .stop) (.split 1048447 .stop .stop)) (.split 699007 (.split 1048447 .stop .stop) (.split 1048447 .stop .stop))))) (.split 262111 (.split 499423 (.split 524221 (.split 524287 (.split 699007 (.split 1048573 .stop .stop) (.split 1048573 .stop .stop)) (.split 699007 .stop .stop)) (.split 524287 (.split 699007 (.split 1048573 .stop .stop) (.split 1048573 .stop .stop)) (.split 699007 .stop .stop))) (.split 524221 (.split 524287 (.split 699007 (.split 1048573 .stop .stop) (.split 1048573 .stop .stop)) (.split 699007 .stop .stop)) (.split 524287 (.split 699007 .stop .stop) (.split 699007 .stop .stop)))) (.split 499423 (.split 524287 (.split 699007 .stop .stop) .stop) .stop)))))))
private def holes6089 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check6089 : test f holes6089 [15607,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [12703,5503,487,19] 15608 tree6089=true := by decide +kernel
private theorem branch6089 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [15607,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [12703,5503,487,19] 15608) : False := by
  apply sound C f holes6089 _ tree6089 _ _ _ st check6089
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree6271 : Tree := (.split 16381 (.move 32763 (.split 34141 (.split 68281 .stop (.split 131071 .stop (.split 249727 .stop (.split 273127 .stop (.split 524287 (.split 1048573 .stop (.move 2097147 (.split 3995647 (.move 7991295 (.move 15982589 (.split 16777183 (.split 17480191 (.split 33548287 .stop .stop) (.split 33548287 .stop .stop)) (.split 17480191 (.split 33548287 .stop .stop) (.split 33548287 .stop .stop))))) (.split 7928863 (.move 15857727 .stop) (.move 15857727 .stop))))) (.move 1048575 (.move 2097149 (.split 3995647 (.move 7991295 .stop) (.split 7928863 .stop .stop))))))))) (.move 68283 (.split 131071 (.split 249727 (.move 499455 (.split 524287 (.split 699007 (.split 1048573 .stop .stop) (.split 1048573 .stop .stop)) (.split 699007 (.move 1398015 .stop) (.move 1398015 .stop)))) (.move 499455 (.split 524287 (.split 699007 (.split 1048573 .stop .stop) (.split 1048573 .stop .stop)) (.split 699007 .stop .stop)))) (.split 249727 (.move 499455 .stop) (.move 499455 .stop)))))) (.move 32763 (.split 34141 (.split 68281 (.split 131071 (.split 249727 (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop)) (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop))) (.split 249727 (.split 262111 (.split 524221 .stop .stop) (.move 524223 .stop)) .stop)) (.split 131071 (.split 249727 (.split 262111 (.split 273127 (.split 524221 .stop .stop) (.split 524221 .stop .stop)) (.split 273127 (.split 524287 .stop .stop) .stop)) .stop) (.split 249727 .stop .stop))) (.move 68283 (.split 131071 (.split 249727 .stop .stop) (.split 249727 .stop .stop))))))
private def holes6271 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check6271 : test f holes6271 [8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [15607,12703,5503,487,19] 15608 tree6271=true := by decide +kernel
private theorem branch6271 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [15607,12703,5503,487,19] 15608) : False := by
  apply sound C f holes6271 _ tree6271 _ _ _ st check6271
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree6403 : Tree := (.split 12703 (.split 15607 (.move 31215 (.move 62429 (.move 124857 (.split 131071 (.move 262143 .stop) (.move 262143 .stop))))) (.move 31215 (.move 62429 (.move 124857 .stop)))) (.split 15607 (.move 31215 (.split 34141 (.split 68281 (.split 131071 .stop .stop) (.split 131071 .stop .stop)) (.move 68283 (.split 131071 .stop .stop)))) (.move 31215 (.split 34141 (.split 68281 .stop .stop) (.move 68283 .stop)))))
private def holes6403 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check6403 : test f holes6403 [1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [8191,5503,487,19] 8192 tree6403=true := by decide +kernel
private theorem branch6403 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1951,397,199,127,61,43,31,3,7,11,13,79,157,313] [8191,5503,487,19] 8192) : False := by
  apply sound C f holes6403 _ tree6403 _ _ _ st check6403
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree6438 : Tree := (.move 3903 (.split 5503 (.split 8191 (.split 12703 (.split 15493 (.split 16381 (.move 32763 (.move 65525 .stop)) (.move 32763 (.move 65525 .stop))) (.split 16381 (.split 31231 (.move 62463 .stop) (.move 62463 .stop)) (.split 31231 (.move 62463 .stop) (.move 62463 .stop)))) (.split 15493 (.split 16381 (.move 32763 (.move 65525 .stop)) (.move 32763 (.move 65525 .stop))) (.split 16381 (.split 31231 (.move 62463 .stop) (.move 62463 .stop)) (.split 31231 (.move 62463 .stop) (.move 62463 .stop))))) (.split 12703 (.split 15493 (.move 30987 .stop) (.move 30987 .stop)) (.split 15493 (.move 30987 .stop) (.move 30987 .stop)))) (.split 8191 (.split 12703 (.split 15493 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.split 16381 (.split 20983 (.move 41967 .stop) (.split 31231 (.move 62463 .stop) .stop)) (.split 20983 (.move 41967 .stop) (.split 31231 .stop .stop)))) (.split 15493 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.split 16381 (.split 20983 (.move 41967 .stop) (.split 31231 .stop .stop)) (.split 20983 (.move 41967 .stop) (.split 31231 .stop .stop))))) (.split 12703 (.split 15493 (.move 30987 .stop) (.split 20983 .stop .stop)) (.split 15493 .stop (.split 20983 .stop .stop))))))
private def holes6438 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check6438 : test f holes6438 [397,199,127,61,43,31,3,7,11,13,79,157,313] [1951,487,19] 1952 tree6438=true := by decide +kernel
private theorem branch6438 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [397,199,127,61,43,31,3,7,11,13,79,157,313] [1951,487,19] 1952) : False := by
  apply sound C f holes6438 _ tree6438 _ _ _ st check6438
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree6544 : Tree := (.split 487 (.move 975 (.move 1949 (.move 3897 (.split 5503 (.split 6367 (.split 8191 (.split 15583 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) (.split 16381 (.move 32763 .stop) (.move 32763 .stop))) (.split 15583 .stop .stop)) (.split 8191 (.split 15583 (.split 16381 (.split 25471 .stop .stop) (.split 25471 .stop .stop)) (.split 16381 (.split 25471 .stop .stop) .stop)) (.split 15583 .stop .stop))) (.split 6367 (.split 8191 (.split 15583 (.split 16381 (.move 32763 .stop) (.move 32763 .stop)) .stop) (.split 15583 .stop .stop)) (.split 8191 (.split 15583 .stop .stop) (.split 15583 .stop .stop))))))) (.move 975 (.move 1949 (.split 1951 (.move 3903 (.split 5503 .stop .stop)) (.move 3903 .stop)))))
private def holes6544 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check6544 : test f holes6544 [199,127,61,43,31,3,7,11,13,79,157,313] [397,19] 398 tree6544=true := by decide +kernel
private theorem branch6544 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [199,127,61,43,31,3,7,11,13,79,157,313] [397,19] 398) : False := by
  apply sound C f holes6544 _ tree6544 _ _ _ st check6544
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree6610 : Tree := (.move 399 (.split 487 (.split 859 (.split 1279 (.split 2557 (.split 5113 .stop .stop) (.move 5115 .stop)) (.split 2539 .stop .stop)) (.split 1279 (.split 2539 .stop (.split 2557 (.split 5113 .stop .stop) (.move 5115 .stop))) (.split 2539 .stop .stop))) (.split 859 (.split 1279 (.split 1951 (.split 2557 .stop .stop) .stop) (.split 1951 .stop .stop)) (.split 1279 (.split 1951 (.split 2539 .stop .stop) .stop) (.split 1951 .stop .stop)))))
private def holes6610 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check6610 : test f holes6610 [127,61,43,31,3,7,11,13,79,157,313] [199,19] 200 tree6610=true := by decide +kernel
private theorem branch6610 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [127,61,43,31,3,7,11,13,79,157,313] [199,19] 200) : False := by
  apply sound C f holes6610 _ tree6610 _ _ _ st check6610
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree6654 : Tree := (.split 199 (.split 397 (.split 487 (.move 975 (.move 1949 .stop)) (.move 975 (.move 1949 .stop))) (.split 487 (.move 975 (.move 1949 .stop)) (.move 975 .stop))) (.move 399 (.split 487 (.split 859 .stop .stop) (.split 859 .stop .stop))))
private def holes6654 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check6654 : test f holes6654 [61,43,31,3,7,11,13,79,157,313] [127,19] 128 tree6654=true := by decide +kernel
private theorem branch6654 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [61,43,31,3,7,11,13,79,157,313] [127,19] 128) : False := by
  apply sound C f holes6654 _ tree6654 _ _ _ st check6654
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree6677 : Tree := (.move 123 (.split 127 (.split 199 (.split 397 (.move 795 .stop) (.move 795 .stop)) (.move 399 (.split 619 .stop .stop))) (.split 199 (.split 397 (.move 795 .stop) .stop) (.move 399 .stop))))
private def holes6677 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check6677 : test f holes6677 [43,31,3,7,11,13,79,157,313] [61,19] 62 tree6677=true := by decide +kernel
private theorem branch6677 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [43,31,3,7,11,13,79,157,313] [61,19] 62) : False := by
  apply sound C f holes6677 _ tree6677 _ _ _ st check6677
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree6696 : Tree := (.split 61 (.split 109 (.split 127 (.move 255 (.split 487 (.move 975 .stop) (.move 975 .stop))) (.move 255 (.split 487 .stop .stop))) (.split 127 (.split 199 (.split 397 (.split 487 (.move 975 .stop) (.move 975 .stop)) (.split 487 (.move 975 .stop) .stop)) (.move 399 (.split 439 .stop (.split 487 .stop .stop)))) (.split 199 (.split 397 .stop .stop) (.move 399 .stop)))) (.split 109 (.split 127 (.move 255 (.move 509 .stop)) (.move 255 .stop)) (.split 127 (.split 199 (.split 397 .stop .stop) (.move 399 .stop)) (.split 199 .stop (.move 399 .stop)))))
private def holes6696 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check6696 : test f holes6696 [31,3,7,11,13,79,157,313] [43,19] 44 tree6696=true := by decide +kernel
private theorem branch6696 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [31,3,7,11,13,79,157,313] [43,19] 44) : False := by
  apply sound C f holes6696 _ tree6696 _ _ _ st check6696
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree6751 : Tree := (.split 43 (.move 87 (.split 127 (.split 199 .stop (.move 399 .stop)) (.split 199 .stop .stop))) (.move 87 (.split 109 .stop (.split 127 (.split 199 .stop .stop) .stop))))
private def holes6751 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check6751 : test f holes6751 [3,7,11,13,79,157,313] [31,19] 32 tree6751=true := by decide +kernel
private theorem branch6751 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3,7,11,13,79,157,313] [31,19] 32) : False := by
  apply sound C f holes6751 _ tree6751 _ _ _ st check6751
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1 : Tree := (.move 5 (.move 9 (.move 17 (.split 19 (.split 31 (.split 37 .stop (.split 43 .stop (.split 61 .stop (.split 109 .stop (.split 127 .stop (.split 151 .stop (.move 303 (.split 379 (.hole 0) (.split 439 (.split 607 (.split 877 .stop (.split 991 .stop (.split 1213 .stop (.move 2427 (.split 3511 .stop (.split 3967 .stop (.move 7935 (.split 8191 (.split 16381 .stop (.split 19423 .stop (.split 37633 .stop (.split 63487 .stop (.move 126975 (.split 131071 (.split 253951 (.split 262111 .stop (.hole 1)) (.split 262111 (.hole 2) (.move 524223 (.split 524287 (.hole 3) (.hole 4))))) (.split 253951 (.hole 5) (.hole 6)))))))) (.hole 7))))))))) (.split 877 (.hole 8) (.hole 9))) (.split 607 (.split 619 (.hole 10) (.split 991 (.split 1213 (.split 1279 .stop (.split 1759 (.hole 11) (.hole 12))) (.split 1279 (.split 2557 (.split 5113 (.hole 13) (.hole 14)) (.hole 15)) (.hole 16))) (.split 1213 (.split 1279 (.split 2557 (.split 3967 (.split 5113 .stop (.split 7933 (.hole 17) (.hole 18))) (.split 5113 (.split 8191 (.split 16381 (.move 32763 (.split 40903 (.split 63487 .stop (.move 126975 (.split 131071 (.split 253951 .stop (.split 300823 .stop (.split 349183 .stop (.hole 19)))) (.hole 20)))) (.hole 21))) (.hole 22)) (.hole 23)) (.hole 24))) (.hole 25)) (.split 1759 (.hole 26) (.hole 27))) (.hole 28)))) (.hole 29))))))))))) (.split 37 (.split 43 .stop (.split 73 .stop (.split 109 (.hole 30) (.split 127 (.move 255 (.split 439 .stop (.split 739 .stop (.hole 31)))) (.hole 32))))) (.split 43 (.move 87 (.hole 33)) (.hole 34)))) (.split 31 (.split 43 (.split 61 (.move 123 (.split 127 (.split 199 (.split 397 (.split 487 .stop (.move 975 (.move 1949 (.split 1951 (.move 3903 (.split 5503 (.hole 35) (.split 8191 (.split 12703 (.split 15607 .stop (.split 16381 .stop (.move 32763 (.move 65525 (.move 131049 (.split 131071 (.split 249727 (.hole 36) (.split 262111 (.hole 37) (.hole 38))) (.hole 39))))))) (.split 15607 (.hole 40) (.hole 41))) (.hole 42)))) (.hole 43))))) (.hole 44)) (.hole 45)) (.hole 46))) (.hole 47)) (.hole 48)) (.hole 49))))))
private def holes1 : List (List ℕ × List ℕ × ℕ) := [([379,31,19,3,7,11,13,79,157,313],[151,127,109,61,43,37],380),([253951,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[262111,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],262112),([262111,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],262112),([524287,131071,8191,607,439,31,19,3,7,11,13,79,157,313],[262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],524288),([131071,8191,607,439,31,19,3,7,11,13,79,157,313],[524287,262111,253951,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],524288),([253951,8191,607,439,31,19,3,7,11,13,79,157,313],[131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],253952),([8191,607,439,31,19,3,7,11,13,79,157,313],[253951,131071,63487,37633,19423,16381,3967,3511,1213,991,877,379,151,127,109,61,43,37],253952),([607,439,31,19,3,7,11,13,79,157,313],[8191,3967,3511,1213,991,877,379,151,127,109,61,43,37],8192),([877,439,31,19,3,7,11,13,79,157,313],[607,379,151,127,109,61,43,37],878),([439,31,19,3,7,11,13,79,157,313],[877,607,379,151,127,109,61,43,37],878),([619,607,31,19,3,7,11,13,79,157,313],[439,379,151,127,109,61,43,37],620),([1759,1213,991,607,31,19,3,7,11,13,79,157,313],[1279,619,439,379,151,127,109,61,43,37],1760),([1213,991,607,31,19,3,7,11,13,79,157,313],[1759,1279,619,439,379,151,127,109,61,43,37],1760),([5113,2557,1279,991,607,31,19,3,7,11,13,79,157,313],[1213,619,439,379,151,127,109,61,43,37],5114),([2557,1279,991,607,31,19,3,7,11,13,79,157,313],[5113,1213,619,439,379,151,127,109,61,43,37],5114),([1279,991,607,31,19,3,7,11,13,79,157,313],[2557,1213,619,439,379,151,127,109,61,43,37],2558),([991,607,31,19,3,7,11,13,79,157,313],[1279,1213,619,439,379,151,127,109,61,43,37],1280),([7933,3967,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[5113,991,619,439,379,151,127,109,61,43,37],7934),([3967,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[7933,5113,991,619,439,379,151,127,109,61,43,37],7934),([131071,40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[349183,300823,253951,63487,3967,991,619,439,379,151,127,109,61,43,37],349184),([40903,16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[131071,63487,3967,991,619,439,379,151,127,109,61,43,37],131072),([16381,8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[40903,3967,991,619,439,379,151,127,109,61,43,37],40904),([8191,5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[16381,3967,991,619,439,379,151,127,109,61,43,37],16382),([5113,2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[8191,3967,991,619,439,379,151,127,109,61,43,37],8192),([2557,1279,1213,607,31,19,3,7,11,13,79,157,313],[5113,3967,991,619,439,379,151,127,109,61,43,37],5114),([1279,1213,607,31,19,3,7,11,13,79,157,313],[2557,991,619,439,379,151,127,109,61,43,37],2558),([1759,1213,607,31,19,3,7,11,13,79,157,313],[1279,991,619,439,379,151,127,109,61,43,37],1760),([1213,607,31,19,3,7,11,13,79,157,313],[1759,1279,991,619,439,379,151,127,109,61,43,37],1760),([607,31,19,3,7,11,13,79,157,313],[1213,991,619,439,379,151,127,109,61,43,37],1214),([31,19,3,7,11,13,79,157,313],[607,439,379,151,127,109,61,43,37],608),([109,37,19,3,7,11,13,79,157,313],[73,43,31],110),([127,37,19,3,7,11,13,79,157,313],[739,439,109,73,43,31],740),([37,19,3,7,11,13,79,157,313],[127,109,73,43,31],128),([43,19,3,7,11,13,79,157,313],[37,31],87),([19,3,7,11,13,79,157,313],[43,37,31],44),([5503,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[487,19],5504),([249727,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[16381,15607,5503,487,19],249728),([262111,131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[249727,16381,15607,5503,487,19],262112),([131071,12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[262111,249727,16381,15607,5503,487,19],262112),([12703,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[131071,16381,15607,5503,487,19],131072),([15607,8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[12703,5503,487,19],15608),([8191,1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[15607,12703,5503,487,19],15608),([1951,397,199,127,61,43,31,3,7,11,13,79,157,313],[8191,5503,487,19],8192),([397,199,127,61,43,31,3,7,11,13,79,157,313],[1951,487,19],1952),([199,127,61,43,31,3,7,11,13,79,157,313],[397,19],398),([127,61,43,31,3,7,11,13,79,157,313],[199,19],200),([61,43,31,3,7,11,13,79,157,313],[127,19],128),([43,31,3,7,11,13,79,157,313],[61,19],62),([31,3,7,11,13,79,157,313],[43,19],44),([3,7,11,13,79,157,313],[31,19],32)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1 : test f holes1 [3,7,11,13,79,157,313] [] 3 tree1=true := by decide +kernel
theorem branch1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [3,7,11,13,79,157,313] [] 3) : False := by
  apply sound C f holes1 _ tree1 _ _ _ st check1
  intro z hz
  simp only [holes1,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch20 C
  · exact branch135 C
  · exact branch547 C
  · exact branch612 C
  · exact branch1141 C
  · exact branch1220 C
  · exact branch1517 C
  · exact branch1620 C
  · exact branch1646 C
  · exact branch1739 C
  · exact branch1830 C
  · exact branch1909 C
  · exact branch2058 C
  · exact branch2181 C
  · exact branch2318 C
  · exact branch2473 C
  · exact branch2525 C
  · exact branch2672 C
  · exact branch2766 C
  · exact branch2953 C
  · exact branch3585 C
  · exact branch3764 C
  · exact branch3874 C
  · exact branch3921 C
  · exact branch3931 C
  · exact branch3946 C
  · exact branch3994 C
  · exact branch4079 C
  · exact branch4137 C
  · exact branch4257 C
  · exact branch4372 C
  · exact branch4418 C
  · exact branch4833 C
  · exact branch4849 C
  · exact branch5022 C
  · exact branch5077 C
  · exact branch5118 C
  · exact branch5270 C
  · exact branch5687 C
  · exact branch5886 C
  · exact branch6089 C
  · exact branch6271 C
  · exact branch6403 C
  · exact branch6438 C
  · exact branch6544 C
  · exact branch6610 C
  · exact branch6654 C
  · exact branch6677 C
  · exact branch6696 C
  · exact branch6751 C
end FiveFour.Supplier11


namespace FiveFour
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)
set_option maxRecDepth 12000 in
theorem bounded_eleven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (res : padicValNat 2 n % 12=6) (div11 : 11 ∣ n) : padicValNat 2 n ≤ 127 := by
  by_contra! large
  obtain ⟨hP,no5,E⟩:=setup h rep
  rw [he] at E
  have p11 : 11 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,div11,h.2.ne'⟩⟩,by decide⟩
  generalize (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5}:Finset ℕ))=P at hP no5 E p11
  generalize padicValNat 2 n=m at E res large
  obtain ⟨s1,s2,s3,s4,-,s6,s7,s8⟩:=facts hP (hK5 4) E
  have hd : 65 ∣ 2^m+1 := by
    have v:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=2) (e0:=6) res
    simpa only [show (1+2^6:ℕ)=65 by decide,Nat.add_comm 1] using v
  have d5 := (show 5 ∣ 65 by decide).trans hd
  have d13 := (show 13 ∣ 65 by decide).trans hd
  have p13 := s2 13 (by decide) (by decide) (by decide) d13
  have p7 := s1 7 (by decide) (by decide) (by decide) 13 p13 (by decide)
  have p3 := s1 3 (by decide) (by decide) (by decide) 11 p11 (by decide)
  have fixed : 313 ∣ 1+5^4 := by decide
  have p313 := s7 313 (by decide) (by decide) (by decide) fixed
  have p157 := s1 157 (by decide) (by decide) (by decide) 313 p313 (by decide)
  have p79 := s1 79 (by decide) (by decide) (by decide) 157 p157 (by decide)
  have ledger : ¬ 5^4 ∣ ∏ p ∈ P,(p+1) := by
    intro dv
    have big := Nat.mul_dvd_mul d5 dv
    have more : 5*5^4 ∣ (2^m+1)*(1+5^4)*(∏ p ∈ P,(p+1)) := by
      rw [show (2^m+1)*(1+5^4)*(∏ p ∈ P,(p+1)) = (1+5^4)*((2^m+1)*(∏ p ∈ P,(p+1))) by ring]
      exact dvd_mul_of_dvd_right big _
    rw [E] at more
    have can : 5^4*5 ∣ 5^4*(2^(m+1)*∏ p ∈ P,p) := by
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using more
    have rem := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5^4) can
    rcases Nat.prime_five.dvd_mul.mp rem with bad|bad
    · exact (by decide : ¬5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow bad)
    · obtain ⟨q,hq,dq⟩:=(Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp bad
      exact no5 (((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP q hq).1).mp dq) ▸ hq)
  let C : Ctx P m :=
    ⟨hP,E,fun c hc h2 hz => s1 c hc h2 (by simpa using hz),
     fun c hc h2 hz => s3 c hc h2 (by simpa using hz),
     fun c hc h2 hz => s6 c hc h2 (by simpa using hz),
     s4 13 (by decide) (by decide) (by decide) d13,s8 313 (by decide) (by decide) (by decide) fixed,ledger,large⟩
  apply Supplier11.branch1 C
  refine ⟨?_,by decide,by simp,?_⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro q hq low
    have le := (hP q hq).1.two_le
    have ne := (hP q hq).2
    omega
end FiveFour

#print axioms FiveFour.bounded_eleven
