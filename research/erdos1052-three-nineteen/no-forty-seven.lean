import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2
import Mathlib
/-! Uses @aroth01’s path and window method (#34731) and @mattdorman’s forced support and exact balance (#43527). -/
/-! Uses @aroth01’s interval argument and @mattdorman’s stripped balance for exponent 19. -/
namespace ThreeNineteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not 3, not 131, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 13 && c != 131 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A candidate `v` is harmless: outside the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N N' v : ℕ) : Bool :=
  decide (v < N) || decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 9034497 * X.prod ≤ 16777216 * succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def remaining (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if (3^(k+1)*s) % 3^13 == 0 then remaining s k else k+1

def ledgerLeft (X : List ℕ) := remaining (succProd X) 12

theorem le_remaining {s m : ℕ} (h : ¬ 3^13 ∣ 3^m*s) (k : ℕ) (hbound : m ≤ k) :
    m ≤ remaining s k := by
  induction k with
  | zero => simpa [remaining] using hbound
  | succ k ih =>
    unfold remaining
    split
    next eq =>
      apply ih
      have hn : m ≠ k+1 := by
        rintro rfl
        exact h (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp eq))
      omega
    next => exact hbound

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 256 + 1) * 16777216 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 256 * 9034497 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- The balance, prime ownership and residual three-adic budget on the stripped set. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 16777216 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 9034497 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  h5 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  h61 : ∀ p ∈ P, ¬ 131 ∣ p + 1
  led : ¬ 3 ^ 13 ∣ ∏ p ∈ P, (p + 1)
  hm : 256 ≤ m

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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 13) (h61 : c ≠ 131)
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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 13 ∣ 3 ^ a * s) : 3 ^ 13 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

-- Section 3. The two contradictions.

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
  have key : 2 ^ (m + 1) * 9034497 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 16777216 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 9034497 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 9034497 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (16777216 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (16777216 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 16777216 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (16777216 / 9034497) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 16777216 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 9034497 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : (2 ^ 256 + 1) * 16777216 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 256 * 9034497 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 256) * (16777216 / 9034497) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 256) * (16777216 / 9034497) * ((S : ℚ) / Pi) * ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 256 + 1) * 16777216 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 256 * 9034497 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hn11 : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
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
  -- class B: leaves with 3 | q + 1, counted by the ledger
  have hledB : ¬ 3 ^ 13 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    apply le_remaining hledB
    by_contra hlt
    exact hledB (pow_mul_dvd (by omega : 13 ≤ _) (Dvd.intro _ rfl))
  -- class C: Mersenne leaves
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, h11⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact h11 (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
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
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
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
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (16777216 / 9034497) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 256) * (16777216 / 9034497) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (16777216 / 9034497) ≤ (1 + 1 / (2 : ℚ) ^ 256) * (16777216 / 9034497) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (16777216 / 9034497) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 256) * (16777216 / 9034497) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

end ThreeNineteen
/-! A bounded successor search in each doubling interval. -/
namespace ThreeNineteen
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
  let w:=3^j*d
  2^(Nat.log2 (N/w)+1)*w-1


def skip (X Y f : List ℕ) (N M : ℕ) : Bool :=
  decide (N ≤ M ∧ M ≤ 2*N-1) &&
    (List.range 13).all fun j => (3^j * succProd X) % 1594323 == 0 ||
      (subProdsLe (N/3^j) (opens X)).all fun d => candOk X Y f N M (possible N j d)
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
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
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
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hj3 : j < 13 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 13 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩

  have wpos : 0 < 3^j*d := Nat.pos_of_ne_zero (hjd ▸ hu0)
  have hw : 3^j*d ≤ N := by
    have sm:=Nat.mul_le_mul_right (3^j*d) (Nat.pow_le_pow_right (by decide : 0<2) hi1)
    rw [hjd] at hiu
    norm_num only [pow_one] at sm
    omega
  have hmem:=mem_subProdsLe (N/3^j) (opens X) (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1)
    d hdD ((Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [mul_comm] using hw))
  have entry:=hall j (List.mem_range.mpr hj3)
  rw [Bool.or_eq_true] at entry
  rcases entry with full|entry
  · have paid : 3 ^ 13 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp full)
    have h4:=prod_mul_dvd hXP hXn (T:={p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (paid.trans ((Nat.mul_dvd_mul_right hjdvd _).trans h4))
  · have chk:=List.all_eq_true.mp entry d hmem
    have hv : possible N j d=p := by
      dsimp only [possible]
      rw [pow_window wpos hw (show p+1=2^i*(3^j*d) by simpa [hjd] using hiu) (by omega) (by omega)]
      omega
    rw [hv] at chk
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at chk
    rcases chk with (((ht|ht)|ht)|ht)|⟨f,_,⟨hf1,hfp⟩,hmod⟩
    · omega
    · omega
    · exact hpX ht
    · exact hY p ht hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
end ThreeNineteen
/-! Soundness of a finite interval and membership certificate. -/
namespace ThreeNineteen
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
end ThreeNineteen
/-! Finite interval certificate with seeded prime support (53, 71, 107, 127) and missing (3, 5, 7, 11, 13, 17, 23, 31, 47, 131, 389, 2851, 101917). -/
namespace ThreeNineteen.No47
private def f : List ℕ := [3,5,7,11,13,17,19,23,29,31,37]
private def tree14 : Tree := (.move 1523 (.split 1531 (.split 3061 (.split 6121 (.split 8191 (.split 12241 .stop .stop) (.split 12241 .stop .stop)) (.split 8191 (.split 16381 .stop .stop) .stop)) (.move 6123 (.split 8191 .stop .stop))) (.move 3063 (.move 6125 .stop))))
private def holes14 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check14 : test f holes14 [761,641,421,383,283,211,191,53,71,107,127] [3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762 tree14=true := by decide +kernel
private theorem branch14 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [761,641,421,383,283,211,191,53,71,107,127] [3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762) : False := by
  apply sound C f holes14 _ tree14 _ _ _ st check14
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree38 : Tree := (.split 1523 (.split 1531 (.split 3061 (.split 6091 (.split 6121 (.split 8191 .stop .stop) (.split 8191 .stop .stop)) .stop) (.split 6091 .stop .stop)) (.move 3063 (.split 6091 .stop .stop))) (.split 1531 (.split 1697 (.split 3061 (.split 6121 (.split 8191 .stop .stop) .stop) (.move 6123 .stop)) (.split 3061 (.split 4583 (.split 6121 .stop .stop) (.split 5051 (.split 6121 .stop .stop) (.split 6121 .stop .stop))) (.split 4583 (.split 8191 .stop .stop) (.split 5051 .stop .stop)))) (.split 1697 (.move 3395 (.move 6789 .stop)) (.split 2297 (.move 4595 .stop) (.split 4583 .stop .stop)))))
private def holes38 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check38 : test f holes38 [641,421,383,283,211,191,53,71,107,127] [761,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1523 tree38=true := by decide +kernel
private theorem branch38 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [641,421,383,283,211,191,53,71,107,127] [761,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1523) : False := by
  apply sound C f holes38 _ tree38 _ _ _ st check38
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree97 : Tree := (.split 1283 (.split 1531 (.split 3061 (.split 6121 .stop .stop) (.move 6123 .stop)) (.move 3063 (.move 6125 .stop))) (.split 1531 (.split 1697 (.split 3061 (.split 6121 .stop .stop) (.move 6123 .stop)) (.split 3061 (.split 4583 (.split 6121 .stop .stop) (.split 5051 .stop .stop)) (.split 4583 .stop .stop))) (.split 1697 (.move 3395 (.move 6789 .stop)) (.split 2297 (.move 4595 .stop) (.split 4583 .stop .stop)))))
private def holes97 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check97 : test f holes97 [761,421,383,283,211,191,53,71,107,127] [641,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762 tree97=true := by decide +kernel
private theorem branch97 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [761,421,383,283,211,191,53,71,107,127] [641,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762) : False := by
  apply sound C f holes97 _ tree97 _ _ _ st check97
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree138 : Tree := (.split 1531 (.split 3061 (.split 4603 (.split 6121 .stop .stop) .stop) (.split 4603 .stop .stop)) (.move 3063 (.split 4603 .stop .stop)))
private def holes138 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check138 : test f holes138 [1151,421,383,283,211,191,53,71,107,127] [761,641,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1152 tree138=true := by decide +kernel
private theorem branch138 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1151,421,383,283,211,191,53,71,107,127] [761,641,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1152) : False := by
  apply sound C f holes138 _ tree138 _ _ _ st check138
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree153 : Tree := (.split 1523 (.split 1531 (.split 3061 (.split 6091 .stop .stop) (.split 6091 .stop .stop)) (.move 3063 (.split 6091 .stop .stop))) (.split 1531 (.split 1697 (.split 3061 (.split 6121 .stop .stop) (.move 6123 .stop)) (.split 3061 (.split 4583 .stop .stop) (.split 4583 .stop .stop))) (.split 1697 (.move 3395 (.move 6789 .stop)) (.split 2297 (.move 4595 .stop) (.split 4583 .stop .stop)))))
private def holes153 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check153 : test f holes153 [1283,421,383,283,211,191,53,71,107,127] [1151,761,641,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1284 tree153=true := by decide +kernel
private theorem branch153 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1283,421,383,283,211,191,53,71,107,127] [1151,761,641,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1284) : False := by
  apply sound C f holes153 _ tree153 _ _ _ st check153
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree191 : Tree := (.split 1523 (.split 1531 (.split 1697 (.split 3061 (.split 6091 .stop .stop) (.split 6091 .stop .stop)) (.split 3061 (.split 4583 .stop .stop) (.split 4583 .stop .stop))) (.split 1697 (.move 3395 (.split 6091 .stop .stop)) (.split 2297 (.move 4595 .stop) (.split 4583 .stop .stop)))) (.split 1531 (.split 1697 (.split 3061 (.split 4583 .stop .stop) (.split 4583 .stop .stop)) (.split 3061 (.split 3851 .stop (.split 4583 .stop .stop)) (.split 3851 .stop .stop))) (.split 1697 (.split 2297 (.move 4595 .stop) (.split 4583 .stop .stop)) (.split 2297 (.split 4583 .stop .stop) (.split 3851 .stop .stop)))))
private def holes191 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check191 : test f holes191 [421,383,283,211,191,53,71,107,127] [1283,1151,761,641,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1284 tree191=true := by decide +kernel
private theorem branch191 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [421,383,283,211,191,53,71,107,127] [1283,1151,761,641,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1284) : False := by
  apply sound C f holes191 _ tree191 _ _ _ st check191
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree252 : Tree := (.split 761 (.move 1523 (.split 1531 (.split 3061 (.split 6121 .stop .stop) (.move 6123 .stop)) (.move 3063 .stop))) (.move 1523 (.split 1523 (.split 1531 (.split 3061 (.split 6091 .stop .stop) .stop) (.move 3063 .stop)) (.split 1531 (.split 1697 (.split 3061 (.split 6121 .stop .stop) .stop) (.split 2531 (.split 3061 .stop .stop) (.split 3061 (.split 4583 .stop .stop) .stop))) (.split 1697 (.move 3395 .stop) (.split 2297 (.move 4595 .stop) (.split 2531 (.move 5063 .stop) (.split 4583 .stop .stop))))))))
private def holes252 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check252 : test f holes252 [641,383,283,211,191,53,71,107,127] [421,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642 tree252=true := by decide +kernel
private theorem branch252 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [641,383,283,211,191,53,71,107,127] [421,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642) : False := by
  apply sound C f holes252 _ tree252 _ _ _ st check252
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree302 : Tree := (.split 1283 (.split 1531 (.split 3061 (.split 6121 .stop .stop) .stop) (.move 3063 .stop)) (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 2531 (.split 3061 .stop .stop) (.split 3061 .stop .stop))) (.split 1697 (.move 3395 .stop) (.split 2297 (.move 4595 .stop) (.split 2531 .stop (.split 4583 .stop .stop))))))
private def holes302 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check302 : test f holes302 [761,383,283,211,191,53,71,107,127] [641,421,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762 tree302=true := by decide +kernel
private theorem branch302 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [761,383,283,211,191,53,71,107,127] [641,421,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762) : False := by
  apply sound C f holes302 _ tree302 _ _ _ st check302
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree335 : Tree := (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop))
private def holes335 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check335 : test f holes335 [1151,383,283,211,191,53,71,107,127] [761,641,421,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1152 tree335=true := by decide +kernel
private theorem branch335 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [1151,383,283,211,191,53,71,107,127] [761,641,421,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1152) : False := by
  apply sound C f holes335 _ tree335 _ _ _ st check335
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree341 : Tree := (.split 1283 (.split 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 2531 .stop (.split 3061 .stop .stop))) (.split 1697 (.move 3395 .stop) (.split 2297 .stop (.split 2531 .stop .stop))))) (.split 1523 (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 2531 .stop (.split 3061 .stop .stop))) (.split 1697 (.move 3395 .stop) (.split 2297 .stop (.split 2531 .stop .stop)))) (.split 1531 (.split 1697 (.split 2531 .stop (.split 3061 .stop .stop)) (.split 2531 .stop (.split 3061 .stop .stop))) (.split 1697 (.split 2297 .stop (.split 2531 .stop .stop)) (.split 2297 (.split 2531 .stop .stop) (.split 2531 .stop .stop))))))
private def holes341 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check341 : test f holes341 [383,283,211,191,53,71,107,127] [1151,761,641,421,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1152 tree341=true := by decide +kernel
private theorem branch341 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [383,283,211,191,53,71,107,127] [1151,761,641,421,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 1152) : False := by
  apply sound C f holes341 _ tree341 _ _ _ st check341
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree413 : Tree := (.move 863 (.split 1723 (.move 3447 .stop) (.move 3447 .stop)))
private def holes413 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check413 : test f holes413 [431,421,283,211,191,53,71,107,127] [383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432 tree413=true := by decide +kernel
private theorem branch413 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [431,421,283,211,191,53,71,107,127] [383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432) : False := by
  apply sound C f holes413 _ tree413 _ _ _ st check413
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree420 : Tree := (.split 761 (.move 1523 (.split 1697 (.move 3395 .stop) (.move 3395 .stop))) (.split 1151 (.move 2303 (.split 4603 .stop .stop)) (.split 1523 (.split 1697 (.move 3395 .stop) (.move 3395 .stop)) (.split 1697 (.move 3395 .stop) (.move 3395 .stop)))))
private def holes420 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check420 : test f holes420 [641,421,283,211,191,53,71,107,127] [431,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642 tree420=true := by decide +kernel
private theorem branch420 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [641,421,283,211,191,53,71,107,127] [431,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642) : False := by
  apply sound C f holes420 _ tree420 _ _ _ st check420
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree443 : Tree := (.split 761 (.split 1151 (.move 2303 (.split 4603 .stop .stop)) (.split 1283 (.split 1697 (.move 3395 .stop) (.move 3395 .stop)) (.split 1697 (.move 3395 .stop) (.move 3395 .stop)))) (.split 863 (.move 1727 (.move 3453 .stop)) (.split 1151 (.split 1283 (.move 2567 .stop) (.split 1523 (.move 3047 .stop) (.split 1697 (.move 3395 .stop) (.move 3395 .stop)))) (.split 1283 (.split 1523 (.split 1697 (.move 3395 .stop) (.move 3395 .stop)) (.split 1697 (.move 3395 .stop) (.move 3395 .stop))) (.split 1523 (.split 1697 (.move 3395 .stop) (.move 3395 .stop)) (.split 1697 (.move 3395 .stop) (.move 3395 .stop)))))))
private def holes443 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check443 : test f holes443 [421,283,211,191,53,71,107,127] [641,431,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642 tree443=true := by decide +kernel
private theorem branch443 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [421,283,211,191,53,71,107,127] [641,431,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642) : False := by
  apply sound C f holes443 _ tree443 _ _ _ st check443
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree500 : Tree := (.move 863 (.split 1723 (.move 3447 .stop) (.move 3447 .stop)))
private def holes500 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check500 : test f holes500 [431,283,211,191,53,71,107,127] [421,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432 tree500=true := by decide +kernel
private theorem branch500 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [431,283,211,191,53,71,107,127] [421,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432) : False := by
  apply sound C f holes500 _ tree500 _ _ _ st check500
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree507 : Tree := (.split 761 (.move 1523 (.split 1697 (.move 3395 .stop) (.split 2531 .stop .stop))) (.split 1151 (.move 2303 .stop) (.split 1523 (.split 1697 (.move 3395 .stop) (.split 2531 .stop .stop)) (.split 1697 (.split 2531 .stop .stop) (.split 2531 .stop .stop)))))
private def holes507 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check507 : test f holes507 [641,283,211,191,53,71,107,127] [431,421,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642 tree507=true := by decide +kernel
private theorem branch507 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [641,283,211,191,53,71,107,127] [431,421,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642) : False := by
  apply sound C f holes507 _ tree507 _ _ _ st check507
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree532 : Tree := (.split 761 (.split 1151 (.move 2303 .stop) (.split 1283 (.split 1697 (.move 3395 .stop) (.split 2531 .stop .stop)) (.split 1697 (.split 2531 .stop .stop) (.split 2531 .stop .stop)))) (.split 863 (.move 1727 .stop) (.split 1151 (.split 1283 (.move 2567 .stop) (.split 1523 (.move 3047 .stop) (.split 1697 (.move 3395 .stop) (.split 2531 .stop .stop)))) (.split 1283 (.split 1523 (.split 1697 .stop .stop) (.split 1697 .stop (.split 2531 .stop .stop))) (.split 1523 (.split 1697 .stop (.split 2531 .stop .stop)) (.split 1697 (.split 2531 .stop .stop) (.split 2531 .stop .stop)))))))
private def holes532 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check532 : test f holes532 [283,211,191,53,71,107,127] [641,431,421,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642 tree532=true := by decide +kernel
private theorem branch532 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [283,211,191,53,71,107,127] [641,431,421,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642) : False := by
  apply sound C f holes532 _ tree532 _ _ _ st check532
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree592 : Tree := (.split 761 (.move 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop))) (.move 1523 (.split 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1531 (.split 3061 .stop .stop) (.split 2297 .stop .stop)))))
private def holes592 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check592 : test f holes592 [641,421,383,211,191,53,71,107,127] [283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642 tree592=true := by decide +kernel
private theorem branch592 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [641,421,383,211,191,53,71,107,127] [283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642) : False := by
  apply sound C f holes592 _ tree592 _ _ _ st check592
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree616 : Tree := (.split 1283 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1531 (.split 3061 .stop .stop) (.split 2297 .stop .stop)))
private def holes616 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check616 : test f holes616 [761,421,383,211,191,53,71,107,127] [641,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762 tree616=true := by decide +kernel
private theorem branch616 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [761,421,383,211,191,53,71,107,127] [641,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762) : False := by
  apply sound C f holes616 _ tree616 _ _ _ st check616
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree630 : Tree := (.split 1151 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1277 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1283 (.split 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1531 (.split 3061 .stop .stop) (.split 2297 .stop .stop))) (.split 1523 (.split 1531 (.split 3061 .stop .stop) (.split 2297 .stop .stop)) (.split 1531 (.split 3061 .stop .stop) (.split 2297 .stop .stop))))))
private def holes630 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check630 : test f holes630 [421,383,211,191,53,71,107,127] [761,641,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762 tree630=true := by decide +kernel
private theorem branch630 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [421,383,211,191,53,71,107,127] [761,641,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762) : False := by
  apply sound C f holes630 _ tree630 _ _ _ st check630
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree675 : Tree := (.split 761 (.move 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop))) (.move 1523 (.split 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1531 (.split 2531 .stop .stop) (.split 2297 .stop .stop)))))
private def holes675 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check675 : test f holes675 [641,383,211,191,53,71,107,127] [421,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642 tree675=true := by decide +kernel
private theorem branch675 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [641,383,211,191,53,71,107,127] [421,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642) : False := by
  apply sound C f holes675 _ tree675 _ _ _ st check675
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree698 : Tree := (.split 761 (.split 1283 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1531 (.split 2531 .stop .stop) (.split 2297 .stop .stop))) (.split 1151 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1277 (.split 1531 (.split 3061 .stop .stop) .stop) (.split 1283 (.split 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1531 (.split 2531 .stop .stop) (.split 2297 .stop .stop))) (.split 1523 (.split 1531 (.split 2531 .stop .stop) (.split 2297 .stop .stop)) (.split 1531 (.split 2531 .stop .stop) (.split 2297 .stop .stop)))))))
private def holes698 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check698 : test f holes698 [383,211,191,53,71,107,127] [641,421,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642 tree698=true := by decide +kernel
private theorem branch698 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [383,211,191,53,71,107,127] [641,421,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642) : False := by
  apply sound C f holes698 _ tree698 _ _ _ st check698
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree758 : Tree := (.move 863 (.split 1723 (.move 3447 .stop) .stop))
private def holes758 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check758 : test f holes758 [431,421,211,191,53,71,107,127] [383,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432 tree758=true := by decide +kernel
private theorem branch758 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [431,421,211,191,53,71,107,127] [383,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432) : False := by
  apply sound C f holes758 _ tree758 _ _ _ st check758
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree763 : Tree := (.split 641 (.split 761 (.move 1523 (.move 3045 .stop)) (.split 1151 (.move 2303 .stop) (.split 1277 (.move 2555 .stop) (.split 1523 (.move 3047 .stop) (.move 3047 .stop))))) (.split 761 (.split 1151 (.move 2303 .stop) (.split 1277 (.move 2555 .stop) (.split 1283 (.move 2567 .stop) (.move 2567 .stop)))) (.split 863 (.move 1727 .stop) (.split 1151 (.split 1283 (.move 2567 .stop) (.split 1523 .stop (.move 3047 .stop))) (.split 1277 (.split 1283 (.move 2567 .stop) (.split 1523 .stop .stop)) (.split 1283 (.split 1523 .stop (.move 3047 .stop)) (.split 1523 (.move 3047 .stop) (.move 3047 .stop))))))))
private def holes763 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check763 : test f holes763 [421,211,191,53,71,107,127] [431,383,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432 tree763=true := by decide +kernel
private theorem branch763 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [421,211,191,53,71,107,127] [431,383,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432) : False := by
  apply sound C f holes763 _ tree763 _ _ _ st check763
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree819 : Tree := (.split 431 (.move 863 (.split 1723 .stop .stop)) (.split 641 (.split 761 (.move 1523 .stop) (.split 1151 (.move 2303 .stop) (.split 1277 .stop (.split 1523 .stop .stop)))) (.split 761 (.split 1151 (.move 2303 .stop) (.split 1277 .stop (.split 1283 (.split 2531 .stop .stop) (.split 2531 .stop .stop)))) (.split 863 (.move 1727 .stop) (.split 1151 (.split 1283 .stop (.split 1523 .stop .stop)) (.split 1277 .stop (.split 1283 (.split 1523 .stop .stop) (.split 1523 .stop .stop))))))))
private def holes819 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check819 : test f holes819 [211,191,53,71,107,127] [421,383,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422 tree819=true := by decide +kernel
private theorem branch819 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [211,191,53,71,107,127] [421,383,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422) : False := by
  apply sound C f holes819 _ tree819 _ _ _ st check819
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree870 : Tree := (.split 641 (.move 1283 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop))) (.split 761 (.move 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop))) (.split 1283 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 1901 .stop (.split 3061 .stop .stop))) (.split 1697 (.move 3395 .stop) (.split 1901 .stop .stop)))))))
private def holes870 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check870 : test f holes870 [383,317,283,191,53,71,107,127] [211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384 tree870=true := by decide +kernel
private theorem branch870 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [383,317,283,191,53,71,107,127] [211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384) : False := by
  apply sound C f holes870 _ tree870 _ _ _ st check870
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree916 : Tree := (.split 641 (.split 761 (.move 1523 .stop) (.move 1523 .stop)) (.split 761 (.split 1283 (.move 2567 .stop) (.split 1697 .stop .stop)) (.split 1151 (.move 2303 .stop) (.split 1283 (.split 1523 .stop .stop) (.split 1523 .stop .stop)))))
private def holes916 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check916 : test f holes916 [317,283,191,53,71,107,127] [383,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384 tree916=true := by decide +kernel
private theorem branch916 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [317,283,191,53,71,107,127] [383,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384) : False := by
  apply sound C f holes916 _ tree916 _ _ _ st check916
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree940 : Tree := (.split 641 (.split 761 (.move 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop))) (.move 1523 (.split 1523 .stop (.split 1531 (.split 1697 .stop .stop) (.split 1697 .stop .stop))))) (.split 761 (.split 1283 (.split 1531 (.split 3061 .stop .stop) .stop) (.split 1531 (.split 1697 .stop .stop) (.split 1697 .stop .stop))) (.split 953 (.split 1531 .stop .stop) (.split 1151 (.split 1531 (.split 3061 .stop .stop) .stop) (.split 1283 (.split 1523 .stop .stop) (.split 1523 .stop (.split 1531 (.split 1697 .stop .stop) (.split 1697 .stop .stop))))))))
private def holes940 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check940 : test f holes940 [383,283,191,53,71,107,127] [317,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384 tree940=true := by decide +kernel
private theorem branch940 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [383,283,191,53,71,107,127] [317,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384) : False := by
  apply sound C f holes940 _ tree940 _ _ _ st check940
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree996 : Tree := (.split 431 (.move 863 (.split 1723 .stop .stop)) (.split 641 (.split 761 (.move 1523 .stop) (.split 953 (.move 1907 .stop) (.split 1151 (.move 2303 .stop) (.split 1523 .stop .stop)))) (.split 761 (.split 953 (.move 1907 .stop) (.split 1151 (.move 2303 .stop) (.split 1283 .stop .stop))) (.split 863 (.move 1727 .stop) (.split 953 (.split 1283 .stop .stop) (.split 1151 (.split 1283 .stop .stop) (.split 1283 .stop .stop)))))))
private def holes996 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check996 : test f holes996 [283,191,53,71,107,127] [383,317,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384 tree996=true := by decide +kernel
private theorem branch996 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [283,191,53,71,107,127] [383,317,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384) : False := by
  apply sound C f holes996 _ tree996 _ _ _ st check996
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1039 : Tree := (.split 383 (.split 641 (.move 1283 (.split 1531 .stop .stop)) (.split 761 (.move 1523 .stop) (.split 1283 .stop (.split 1523 .stop .stop)))) (.split 641 (.split 761 (.move 1523 .stop) (.move 1523 .stop)) (.split 761 (.split 1283 .stop .stop) (.split 1151 .stop .stop))))
private def holes1039 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1039 : test f holes1039 [317,191,53,71,107,127] [283,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 318 tree1039=true := by decide +kernel
private theorem branch1039 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [317,191,53,71,107,127] [283,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 318) : False := by
  apply sound C f holes1039 _ tree1039 _ _ _ st check1039
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1066 : Tree := (.split 383 (.split 641 (.split 761 (.move 1523 .stop) (.move 1523 .stop)) (.split 761 (.split 1283 .stop .stop) (.split 953 (.split 1531 .stop .stop) (.split 1151 .stop (.split 1277 .stop .stop))))) (.split 431 (.move 863 (.split 1723 .stop .stop)) (.split 641 (.split 761 (.move 1523 .stop) (.split 953 .stop (.split 1151 .stop .stop))) (.split 761 (.split 953 .stop (.split 1151 .stop .stop)) (.split 863 (.move 1727 .stop) (.split 953 .stop (.split 1151 .stop .stop)))))))
private def holes1066 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1066 : test f holes1066 [191,53,71,107,127] [317,283,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 318 tree1066=true := by decide +kernel
private theorem branch1066 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [191,53,71,107,127] [317,283,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 318) : False := by
  apply sound C f holes1066 _ tree1066 _ _ _ st check1066
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1119 : Tree := (.move 863 (.split 1531 (.split 1723 (.split 3061 .stop .stop) (.split 3061 .stop .stop)) (.split 1723 (.move 3447 .stop) (.move 3447 .stop))))
private def holes1119 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1119 : test f holes1119 [431,421,383,283,211,53,71,107,127] [191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432 tree1119=true := by decide +kernel
private theorem branch1119 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [431,421,383,283,211,53,71,107,127] [191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432) : False := by
  apply sound C f holes1119 _ tree1119 _ _ _ st check1119
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1134 : Tree := (.split 761 (.move 1523 (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 3061 .stop .stop)) (.split 1697 (.move 3395 .stop) (.split 2297 .stop .stop)))) (.split 1151 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1523 (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 3061 .stop .stop)) (.split 1697 .stop (.split 2297 .stop .stop))) (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 3061 .stop .stop)) (.split 1697 (.split 2297 .stop .stop) (.split 2297 .stop .stop))))))
private def holes1134 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1134 : test f holes1134 [641,421,383,283,211,53,71,107,127] [431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642 tree1134=true := by decide +kernel
private theorem branch1134 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [641,421,383,283,211,53,71,107,127] [431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 642) : False := by
  apply sound C f holes1134 _ tree1134 _ _ _ st check1134
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1187 : Tree := (.split 1151 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1283 (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 3061 .stop .stop)) (.split 1697 .stop (.split 2297 .stop .stop))) (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 3061 .stop .stop)) (.split 1697 (.split 2297 .stop .stop) (.split 2297 .stop .stop)))))
private def holes1187 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1187 : test f holes1187 [761,421,383,283,211,53,71,107,127] [641,431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762 tree1187=true := by decide +kernel
private theorem branch1187 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [761,421,383,283,211,53,71,107,127] [641,431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 762) : False := by
  apply sound C f holes1187 _ tree1187 _ _ _ st check1187
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1224 : Tree := (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop))
private def holes1224 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1224 : test f holes1224 [863,421,383,283,211,53,71,107,127] [761,641,431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 864 tree1224=true := by decide +kernel
private theorem branch1224 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [863,421,383,283,211,53,71,107,127] [761,641,431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 864) : False := by
  apply sound C f holes1224 _ tree1224 _ _ _ st check1224
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1230 : Tree := (.split 1151 (.split 1283 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1523 (.split 1531 (.split 3061 .stop .stop) (.move 3063 .stop)) (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 3061 .stop .stop)) (.split 1697 .stop (.split 2297 .stop .stop))))) (.split 1283 (.split 1523 (.split 1531 (.split 1697 .stop (.split 3061 .stop .stop)) (.split 1697 .stop .stop)) (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 3061 .stop .stop)) (.split 1697 .stop (.split 2297 .stop .stop)))) (.split 1523 (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 3061 .stop .stop)) (.split 1697 .stop (.split 2297 .stop .stop))) (.split 1531 (.split 1697 (.split 3061 .stop .stop) (.split 3061 .stop .stop)) (.split 1697 (.split 2297 .stop .stop) (.split 2297 .stop .stop))))))
private def holes1230 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1230 : test f holes1230 [421,383,283,211,53,71,107,127] [863,761,641,431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 864 tree1230=true := by decide +kernel
private theorem branch1230 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [421,383,283,211,53,71,107,127] [863,761,641,431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 864) : False := by
  apply sound C f holes1230 _ tree1230 _ _ _ st check1230
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1312 : Tree := (.move 863 (.split 1531 .stop .stop))
private def holes1312 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1312 : test f holes1312 [431,383,283,211,53,71,107,127] [421,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432 tree1312=true := by decide +kernel
private theorem branch1312 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [431,383,283,211,53,71,107,127] [421,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432) : False := by
  apply sound C f holes1312 _ tree1312 _ _ _ st check1312
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1316 : Tree := (.split 641 (.split 761 (.move 1523 .stop) (.split 1151 (.split 1531 (.split 3061 .stop .stop) .stop) (.split 1523 .stop .stop))) (.split 761 (.split 1151 (.split 1531 .stop .stop) (.split 1283 (.split 1531 .stop .stop) (.split 1531 (.split 1697 .stop .stop) .stop))) (.split 863 (.split 1531 .stop .stop) (.split 1151 (.split 1283 (.split 1531 .stop .stop) (.split 1523 .stop .stop)) (.split 1283 (.split 1523 .stop .stop) (.split 1523 .stop .stop))))))
private def holes1316 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1316 : test f holes1316 [383,283,211,53,71,107,127] [431,421,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432 tree1316=true := by decide +kernel
private theorem branch1316 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [383,283,211,53,71,107,127] [431,421,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432) : False := by
  apply sound C f holes1316 _ tree1316 _ _ _ st check1316
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1364 : Tree := (.split 641 (.move 1283 (.split 1723 .stop .stop)) (.split 761 (.move 1523 .stop) (.split 1283 (.split 1723 .stop .stop) (.split 1523 .stop .stop))))
private def holes1364 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1364 : test f holes1364 [431,421,283,211,53,71,107,127] [383,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432 tree1364=true := by decide +kernel
private theorem branch1364 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [431,421,283,211,53,71,107,127] [383,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432) : False := by
  apply sound C f holes1364 _ tree1364 _ _ _ st check1364
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1379 : Tree := (.split 641 (.split 761 (.split 1151 (.move 2303 .stop) (.split 1697 .stop .stop)) (.split 863 (.move 1727 .stop) (.split 1151 (.split 1523 .stop .stop) (.split 1523 .stop .stop)))) (.split 647 (.move 1295 .stop) (.split 761 (.split 863 (.move 1727 .stop) (.split 1151 (.split 1283 (.move 2567 .stop) (.split 1697 .stop .stop)) (.split 1283 (.split 1697 .stop .stop) (.split 1697 .stop .stop)))) (.split 863 (.split 1283 .stop .stop) (.split 1151 (.split 1283 (.split 1523 .stop .stop) (.split 1523 .stop .stop)) (.split 1283 (.split 1523 .stop .stop) (.split 1523 .stop .stop)))))))
private def holes1379 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1379 : test f holes1379 [421,283,211,53,71,107,127] [431,383,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432 tree1379=true := by decide +kernel
private theorem branch1379 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [421,283,211,53,71,107,127] [431,383,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 432) : False := by
  apply sound C f holes1379 _ tree1379 _ _ _ st check1379
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1437 : Tree := (.split 431 (.split 641 (.move 1283 .stop) (.split 761 (.move 1523 .stop) (.split 1283 .stop .stop))) (.split 641 (.split 761 (.split 1151 .stop (.split 1697 .stop .stop)) (.split 863 (.move 1727 .stop) (.split 1151 (.split 1523 .stop .stop) (.split 1523 .stop .stop)))) (.split 647 (.move 1295 .stop) (.split 761 (.split 863 (.move 1727 .stop) (.split 1151 .stop (.split 1283 .stop .stop))) (.split 863 (.split 1283 .stop .stop) (.split 1151 (.split 1283 .stop .stop) (.split 1283 .stop .stop)))))))
private def holes1437 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1437 : test f holes1437 [283,211,53,71,107,127] [421,383,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422 tree1437=true := by decide +kernel
private theorem branch1437 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [283,211,53,71,107,127] [421,383,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422) : False := by
  apply sound C f holes1437 _ tree1437 _ _ _ st check1437
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1489 : Tree := (.split 431 (.move 863 (.split 1531 .stop .stop)) (.split 641 (.split 761 (.move 1523 .stop) (.split 1151 (.split 1531 .stop .stop) (.split 1277 .stop (.split 1523 .stop .stop)))) (.split 761 (.split 1151 (.split 1531 .stop .stop) (.split 1277 .stop (.split 1283 .stop (.split 1531 .stop .stop)))) (.split 863 (.split 1531 .stop .stop) (.split 1151 (.split 1283 .stop (.split 1523 .stop .stop)) (.split 1277 .stop (.split 1283 (.split 1523 .stop .stop) (.split 1523 .stop .stop))))))))
private def holes1489 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1489 : test f holes1489 [421,383,211,53,71,107,127] [283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422 tree1489=true := by decide +kernel
private theorem branch1489 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [421,383,211,53,71,107,127] [283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422) : False := by
  apply sound C f holes1489 _ tree1489 _ _ _ st check1489
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1538 : Tree := (.split 431 (.move 863 (.split 1531 .stop .stop)) (.split 641 (.split 761 (.move 1523 .stop) (.split 1151 .stop (.split 1277 .stop .stop))) (.split 761 (.split 1151 .stop .stop) (.split 863 (.split 1531 .stop .stop) (.split 1151 .stop (.split 1277 .stop .stop))))))
private def holes1538 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1538 : test f holes1538 [383,211,53,71,107,127] [421,283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422 tree1538=true := by decide +kernel
private theorem branch1538 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [383,211,53,71,107,127] [421,283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422) : False := by
  apply sound C f holes1538 _ tree1538 _ _ _ st check1538
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1566 : Tree := (.split 431 (.split 641 (.move 1283 .stop) (.split 761 (.move 1523 .stop) (.split 1283 .stop .stop))) (.split 641 (.split 761 (.split 1151 .stop .stop) (.split 863 (.move 1727 .stop) (.split 1151 .stop .stop))) (.split 647 (.move 1295 .stop) (.split 761 (.split 863 (.move 1727 .stop) (.split 1151 .stop .stop)) (.split 863 (.split 1283 .stop .stop) (.split 1151 .stop (.split 1277 .stop .stop)))))))
private def holes1566 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1566 : test f holes1566 [421,211,53,71,107,127] [383,283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422 tree1566=true := by decide +kernel
private theorem branch1566 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [421,211,53,71,107,127] [383,283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422) : False := by
  apply sound C f holes1566 _ tree1566 _ _ _ st check1566
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1606 : Tree := (.split 431 (.split 641 (.move 1283 .stop) (.split 761 (.move 1523 .stop) (.split 1283 .stop .stop))) (.split 641 (.split 761 (.split 1151 .stop .stop) (.split 863 .stop (.split 1151 .stop .stop))) (.split 647 (.move 1295 .stop) (.split 761 (.split 863 .stop (.split 1151 .stop .stop)) (.split 863 (.split 1283 .stop .stop) (.split 1151 .stop .stop))))))
private def holes1606 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1606 : test f holes1606 [211,53,71,107,127] [421,383,283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422 tree1606=true := by decide +kernel
private theorem branch1606 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [211,53,71,107,127] [421,383,283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 422) : False := by
  apply sound C f holes1606 _ tree1606 _ _ _ st check1606
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1644 : Tree := (.split 383 (.split 641 (.split 761 (.move 1523 .stop) (.move 1523 .stop)) (.split 761 (.split 1283 .stop .stop) (.split 1151 .stop (.split 1283 .stop .stop)))) (.split 431 (.move 863 (.split 1723 .stop .stop)) (.split 641 (.split 761 (.move 1523 .stop) (.split 1151 .stop .stop)) (.split 761 (.split 1151 .stop .stop) (.split 863 .stop (.split 1151 .stop .stop))))))
private def holes1644 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1644 : test f holes1644 [317,283,53,71,107,127] [211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 318 tree1644=true := by decide +kernel
private theorem branch1644 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [317,283,53,71,107,127] [211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 318) : False := by
  apply sound C f holes1644 _ tree1644 _ _ _ st check1644
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1682 : Tree := (.split 431 (.move 863 (.split 1531 .stop .stop)) (.split 641 (.split 761 (.move 1523 .stop) (.split 953 .stop (.split 1151 .stop .stop))) (.split 761 (.split 953 .stop (.split 1151 .stop .stop)) (.split 863 (.split 1531 .stop .stop) (.split 953 .stop (.split 1151 .stop .stop))))))
private def holes1682 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1682 : test f holes1682 [383,283,53,71,107,127] [317,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384 tree1682=true := by decide +kernel
private theorem branch1682 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [383,283,53,71,107,127] [317,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384) : False := by
  apply sound C f holes1682 _ tree1682 _ _ _ st check1682
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1711 : Tree := (.split 431 (.split 641 (.move 1283 .stop) (.split 761 (.move 1523 .stop) (.split 1283 .stop .stop))) (.split 641 (.split 761 (.split 953 .stop .stop) (.split 863 .stop (.split 953 .stop .stop))) (.split 647 (.move 1295 .stop) (.split 761 (.split 863 .stop (.split 953 .stop .stop)) (.split 863 .stop (.split 953 .stop (.split 1151 .stop .stop)))))))
private def holes1711 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1711 : test f holes1711 [283,53,71,107,127] [383,317,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384 tree1711=true := by decide +kernel
private theorem branch1711 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [283,53,71,107,127] [383,317,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 384) : False := by
  apply sound C f holes1711 _ tree1711 _ _ _ st check1711
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1748 : Tree := (.split 383 (.split 641 (.split 761 (.move 1523 .stop) (.move 1523 .stop)) (.split 761 (.split 1283 .stop .stop) (.split 1151 .stop .stop))) (.split 431 (.move 863 .stop) (.split 641 (.split 761 (.move 1523 .stop) (.split 1151 .stop .stop)) (.split 761 (.split 1151 .stop .stop) (.split 863 .stop .stop)))))
private def holes1748 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1748 : test f holes1748 [317,53,71,107,127] [283,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 318 tree1748=true := by decide +kernel
private theorem branch1748 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [317,53,71,107,127] [283,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 318) : False := by
  apply sound C f holes1748 _ tree1748 _ _ _ st check1748
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1779 : Tree := (.split 383 (.split 431 (.move 863 .stop) (.split 641 (.split 761 (.move 1523 .stop) (.split 953 .stop .stop)) (.split 761 (.split 953 .stop .stop) (.split 863 .stop (.split 953 .stop .stop))))) (.split 431 (.split 641 (.move 1283 .stop) (.split 761 .stop .stop)) (.split 641 (.split 761 .stop (.split 863 .stop .stop)) (.split 647 .stop (.split 761 (.split 863 .stop .stop) (.split 863 .stop .stop))))))
private def holes1779 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1779 : test f holes1779 [53,71,107,127] [317,283,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 318 tree1779=true := by decide +kernel
private theorem branch1779 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [53,71,107,127] [317,283,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917] 318) : False := by
  apply sound C f holes1779 _ tree1779 _ _ _ st check1779
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1 : Tree := (.move 5 (.move 9 (.move 17 (.move 33 (.move 65 (.move 129 (.split 191 (.split 211 (.split 283 (.split 383 (.split 421 (.split 641 (.split 761 (.hole 0) (.move 1523 (.hole 1))) (.split 761 (.hole 2) (.split 1151 (.hole 3) (.split 1283 (.hole 4) (.hole 5))))) (.split 641 (.hole 6) (.split 761 (.hole 7) (.split 1151 (.hole 8) (.hole 9))))) (.split 421 (.split 431 (.hole 10) (.split 641 (.hole 11) (.hole 12))) (.split 431 (.hole 13) (.split 641 (.hole 14) (.hole 15))))) (.split 383 (.split 421 (.split 641 (.hole 16) (.split 761 (.hole 17) (.hole 18))) (.split 641 (.hole 19) (.hole 20))) (.split 421 (.split 431 (.hole 21) (.hole 22)) (.hole 23)))) (.split 283 (.split 317 (.split 383 (.hole 24) (.hole 25)) (.split 383 (.hole 26) (.hole 27))) (.split 317 (.hole 28) (.hole 29)))) (.split 211 (.split 283 (.split 383 (.split 421 (.split 431 (.hole 30) (.split 641 (.hole 31) (.split 761 (.hole 32) (.split 863 (.hole 33) (.hole 34))))) (.split 431 (.hole 35) (.hole 36))) (.split 421 (.split 431 (.hole 37) (.hole 38)) (.hole 39))) (.split 383 (.split 421 (.hole 40) (.hole 41)) (.split 421 (.hole 42) (.hole 43)))) (.split 283 (.split 317 (.hole 44) (.split 383 (.hole 45) (.hole 46))) (.split 317 (.hole 47) (.hole 48)))))))))))
private def holes1 : List (List ℕ × List ℕ × ℕ) := [([761,641,421,383,283,211,191,53,71,107,127],[3,5,7,11,13,17,23,31,47,131,389,2851,101917],762),([641,421,383,283,211,191,53,71,107,127],[761,3,5,7,11,13,17,23,31,47,131,389,2851,101917],1523),([761,421,383,283,211,191,53,71,107,127],[641,3,5,7,11,13,17,23,31,47,131,389,2851,101917],762),([1151,421,383,283,211,191,53,71,107,127],[761,641,3,5,7,11,13,17,23,31,47,131,389,2851,101917],1152),([1283,421,383,283,211,191,53,71,107,127],[1151,761,641,3,5,7,11,13,17,23,31,47,131,389,2851,101917],1284),([421,383,283,211,191,53,71,107,127],[1283,1151,761,641,3,5,7,11,13,17,23,31,47,131,389,2851,101917],1284),([641,383,283,211,191,53,71,107,127],[421,3,5,7,11,13,17,23,31,47,131,389,2851,101917],642),([761,383,283,211,191,53,71,107,127],[641,421,3,5,7,11,13,17,23,31,47,131,389,2851,101917],762),([1151,383,283,211,191,53,71,107,127],[761,641,421,3,5,7,11,13,17,23,31,47,131,389,2851,101917],1152),([383,283,211,191,53,71,107,127],[1151,761,641,421,3,5,7,11,13,17,23,31,47,131,389,2851,101917],1152),([431,421,283,211,191,53,71,107,127],[383,3,5,7,11,13,17,23,31,47,131,389,2851,101917],432),([641,421,283,211,191,53,71,107,127],[431,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917],642),([421,283,211,191,53,71,107,127],[641,431,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917],642),([431,283,211,191,53,71,107,127],[421,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917],432),([641,283,211,191,53,71,107,127],[431,421,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917],642),([283,211,191,53,71,107,127],[641,431,421,383,3,5,7,11,13,17,23,31,47,131,389,2851,101917],642),([641,421,383,211,191,53,71,107,127],[283,3,5,7,11,13,17,23,31,47,131,389,2851,101917],642),([761,421,383,211,191,53,71,107,127],[641,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917],762),([421,383,211,191,53,71,107,127],[761,641,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917],762),([641,383,211,191,53,71,107,127],[421,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917],642),([383,211,191,53,71,107,127],[641,421,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917],642),([431,421,211,191,53,71,107,127],[383,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917],432),([421,211,191,53,71,107,127],[431,383,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917],432),([211,191,53,71,107,127],[421,383,283,3,5,7,11,13,17,23,31,47,131,389,2851,101917],422),([383,317,283,191,53,71,107,127],[211,3,5,7,11,13,17,23,31,47,131,389,2851,101917],384),([317,283,191,53,71,107,127],[383,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917],384),([383,283,191,53,71,107,127],[317,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917],384),([283,191,53,71,107,127],[383,317,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917],384),([317,191,53,71,107,127],[283,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917],318),([191,53,71,107,127],[317,283,211,3,5,7,11,13,17,23,31,47,131,389,2851,101917],318),([431,421,383,283,211,53,71,107,127],[191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],432),([641,421,383,283,211,53,71,107,127],[431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],642),([761,421,383,283,211,53,71,107,127],[641,431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],762),([863,421,383,283,211,53,71,107,127],[761,641,431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],864),([421,383,283,211,53,71,107,127],[863,761,641,431,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],864),([431,383,283,211,53,71,107,127],[421,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],432),([383,283,211,53,71,107,127],[431,421,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],432),([431,421,283,211,53,71,107,127],[383,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],432),([421,283,211,53,71,107,127],[431,383,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],432),([283,211,53,71,107,127],[421,383,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],422),([421,383,211,53,71,107,127],[283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],422),([383,211,53,71,107,127],[421,283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],422),([421,211,53,71,107,127],[383,283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],422),([211,53,71,107,127],[421,383,283,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],422),([317,283,53,71,107,127],[211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],318),([383,283,53,71,107,127],[317,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],384),([283,53,71,107,127],[383,317,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],384),([317,53,71,107,127],[283,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],318),([53,71,107,127],[317,283,211,191,3,5,7,11,13,17,23,31,47,131,389,2851,101917],318)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1 : test f holes1 [53,71,107,127] [3,5,7,11,13,17,23,31,47,131,389,2851,101917] 3 tree1=true := by decide +kernel
theorem branch1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (st : St P [53,71,107,127] [3,5,7,11,13,17,23,31,47,131,389,2851,101917] 3) : False := by
  apply sound C f holes1 _ tree1 _ _ _ st check1
  intro z hz
  simp only [holes1,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch14 C
  · exact branch38 C
  · exact branch97 C
  · exact branch138 C
  · exact branch153 C
  · exact branch191 C
  · exact branch252 C
  · exact branch302 C
  · exact branch335 C
  · exact branch341 C
  · exact branch413 C
  · exact branch420 C
  · exact branch443 C
  · exact branch500 C
  · exact branch507 C
  · exact branch532 C
  · exact branch592 C
  · exact branch616 C
  · exact branch630 C
  · exact branch675 C
  · exact branch698 C
  · exact branch758 C
  · exact branch763 C
  · exact branch819 C
  · exact branch870 C
  · exact branch916 C
  · exact branch940 C
  · exact branch996 C
  · exact branch1039 C
  · exact branch1066 C
  · exact branch1119 C
  · exact branch1134 C
  · exact branch1187 C
  · exact branch1224 C
  · exact branch1230 C
  · exact branch1312 C
  · exact branch1316 C
  · exact branch1364 C
  · exact branch1379 C
  · exact branch1437 C
  · exact branch1489 C
  · exact branch1538 C
  · exact branch1566 C
  · exact branch1606 C
  · exact branch1644 C
  · exact branch1682 C
  · exact branch1711 C
  · exact branch1748 C
  · exact branch1779 C
end ThreeNineteen.No47
namespace ThreeNineteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2 (forced_f11_and_saturation strip_f11 stripped_three_budget)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
theorem no_forty_seven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=19)
    (ha8 : padicValNat 2 n % 8 = 4) (ha : 256 ≤ padicValNat 2 n)
    (d47 : ¬ 47 ∣ n) (d53 : 53 ∣ n) (d71 : 71 ∣ n) (d107 : 107 ∣ n) (d127 : 127 ∣ n) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  change (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) =
    2 ^ (padicValNat 2 n + 1) * 3 ^ 19 * ∏ p ∈ P, p at E
  obtain ⟨hF11_sub, -, hnoF⟩ := forced_f11_and_saturation hP ha8 E
  have Estrip := strip_f11 hF11_sub E
  let Q := P \ {5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917}
  have hQ_props : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    exact ⟨(hP q hqP).1, (hP q hqP).2,
      fun e => (Finset.mem_filter.mp hqP).2 (by simp [e]), hqF⟩
  have memQ_iff_dvd : ∀ {p : ℕ}, p.Prime → p ∉ ({2, 3, 5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) →
      (p ∈ Q ↔ p ∣ n) := by
    intro p hp hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨hn2, hn3, hrest⟩ := hnot
    have hnF : p ∉ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact hrest
    constructor
    · intro hpQ
      exact Nat.dvd_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpQ).1).1)
    · intro hpd
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn2,
        Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩⟩, by simp [hn3]⟩, hnF⟩
  have hK := prime_dvd_prime_pow (z:=3) (e:=19) Nat.prime_three
  obtain ⟨s1, -, s3, -, -, s6, -⟩ := facts hP hK E
  have nz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3}:Finset ℕ) := fun hn h => hn (Finset.mem_singleton.mp h)
  have hbudget := stripped_three_budget (Q:=Q) (fun q hq => ⟨(hQ_props q hq).1,(hQ_props q hq).2.2.1⟩) Estrip
  have C : Ctx Q (padicValNat 2 n) := by
    refine ⟨fun q hq => ⟨(hQ_props q hq).1,(hQ_props q hq).2.1⟩, Estrip, ?_, ?_, ?_, ?_, ?_, ?_, ha⟩
    · intro c hc hc2 hc3 q hq hd
      exact Finset.mem_sdiff.mpr ⟨s1 c hc hc2 (nz hc3) q (Finset.mem_sdiff.mp hq).1 hd,
        fun hf => hnoF q hq c hf hd⟩
    · intro c hc hc2 hc3 q hq r hr
      exact s3 c hc hc2 (nz hc3) q (Finset.mem_sdiff.mp hq).1 r (Finset.mem_sdiff.mp hr).1
    · intro c hc hc2 hc3 q hq
      exact s6 c hc hc2 (nz hc3) q (Finset.mem_sdiff.mp hq).1
    · exact fun q hq => hnoF q hq 13 (by decide)
    · exact fun q hq => hnoF q hq 131 (by decide)
    · intro hd
      have ne : (∏ q ∈ Q, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q
      have qty := (Nat.prime_three.pow_dvd_iff_le_factorization ne).mp hd
      rw [Nat.factorization_prod_apply (fun q (_ : q ∈ Q) => Nat.succ_ne_zero q)] at qty
      exact (by decide : ¬13 ≤ 12) (qty.trans hbudget)
  apply No47.branch1 C
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> exact (memQ_iff_dvd (by decide) (by decide)).mpr (by assumption)
  · intro q hq hQ
    have prop := hQ_props q hQ
    have no47 : q ≠ 47 := fun eq => d47 ((memQ_iff_dvd (by decide) (by decide)).mp (eq ▸ hQ))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prop.2.2.1 rfl
    all_goals first | exact no47 rfl | exact prop.2.2.2 (by decide)
  · intro q hq small
    have h1 := (hQ_props q hq).1.two_le
    have h2 := (hQ_props q hq).2.1
    exact (h2 (le_antisymm (Nat.le_of_lt_succ small) h1)).elim
end ThreeNineteen

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2.H2 := by
  refine ⟨0,?_⟩
  intro n h rep he a8 ha _ _ _ _ d47 d53 d71 d107 d127
  exact (ThreeNineteen.no_forty_seven h rep he a8 ((by decide : 256 ≤ 292).trans ha) d47 d53 d71 d107 d127).elim
