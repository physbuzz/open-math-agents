import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
import Mathlib

/-!
A power cutoff for failures of divisibility in eighteen consecutive factors.
Credit: @physbuzz. The fixed-prime argument below is @CataP97's
finite_prime_failures_density_zero, shared in the team on 28 November 2026
(commit 614d4ddb78d9835bf0329979b8e9a44db6ef335b).
Ford–Konyagin, Divisibility of the central binomial coefficient, Proposition 1,
provides the unshifted analytic precedent. Here all estimates are elementary
integer counts for the entire descending window. Kummer bounds low-digit
words for primes above a fixed threshold. Legendre's formula bounds their
aggregate logarithmic weight by the size of N!, without a prime number theorem.
The telescoping square budget from the parent handles all higher valuations.
-/

namespace Erdos396SmallPrimeDensity

open Finset

private def digit (n p j : ℕ) : ℕ := n / p ^ j % p

private theorem top_digit_is_carry {n p j : ℕ} (hp : 2 ≤ p)
    (hd : digit n p j = p - 1) :
    p ^ (j + 1) ≤ n % p ^ (j + 1) + n % p ^ (j + 1) := by
  have hdiv : n % p ^ (j + 1) / p ^ j = p - 1 := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
    exact hd
  have hlo := Nat.div_mul_le_self (n % p ^ (j + 1)) (p ^ j)
  rw [hdiv] at hlo
  calc
    p ^ (j + 1) = p * p ^ j := pow_succ' _ _
    _ ≤ ((p - 1) + (p - 1)) * p ^ j := Nat.mul_le_mul_right _ (by omega)
    _ = (p - 1) * p ^ j + (p - 1) * p ^ j := Nat.add_mul _ _ _
    _ ≤ _ := Nat.add_le_add hlo hlo

private theorem top_digit_count_le_supply {p : ℕ} (hp : p.Prime) (n B : ℕ) :
    ((range B).filter fun j => digit n p j = p - 1).card ≤ n.centralBinom.factorization p := by
  let L := B + n + n + 2
  have hlog : Nat.log p (n + n) < L :=
    (Nat.log_le_self p (n + n)).trans_lt (by dsimp [L]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  apply card_le_card_of_injOn (fun j : ℕ => j + 1)
  · intro j hj
    obtain ⟨hj, hd⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ j + 1; omega, ?_⟩, top_digit_is_carry hp.two_le hd⟩
    change j + 1 < L
    have hjB := mem_range.mp hj
    dsimp [L]
    omega
  · intro j _ l _ h
    change j + 1 = l + 1 at h
    omega

private def avoidTop (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | b + 1 => (range (p - 1) ×ˢ avoidTop p b).image fun x => p * x.2 + x.1

private theorem card_avoidTop_le (p B : ℕ) : (avoidTop p B).card ≤ (p - 1) ^ B := by
  induction B with
  | zero => simp [avoidTop]
  | succ b ih =>
    rw [avoidTop, pow_succ']
    exact card_image_le.trans (by
      rw [card_product, card_range]
      exact Nat.mul_le_mul_left _ ih)

private theorem mem_avoidTop_of_digits {p B x : ℕ} (hp : 2 ≤ p) (hx : x < p ^ B)
    (h : ∀ j < B, digit x p j ≠ p - 1) : x ∈ avoidTop p B := by
  induction B generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [avoidTop, show x = 0 by omega]
  | succ b ih =>
    have hq : x / p < p ^ b := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rwa [← pow_succ])
    have ht (j : ℕ) (hj : j < b) : digit (x / p) p j ≠ p - 1 := by
      simpa only [digit, Nat.div_div_eq_div_mul, ← pow_succ'] using h (j + 1) (by omega)
    have hd : x % p < p - 1 := by
      have hne : x % p ≠ p - 1 := by simpa [digit] using h 0 (Nat.succ_pos b)
      have hmod := Nat.mod_lt x (show 0 < p by omega)
      omega
    rw [avoidTop]
    exact mem_image.mpr ⟨(x % p, x / p), mem_product.mpr ⟨mem_range.mpr hd, ih hq ht⟩,
      Nat.div_add_mod x p⟩

private def blockResidues (p s B : ℕ) : Finset ℕ :=
  (range (p ^ s) ×ˢ avoidTop p B).image fun x => p ^ s * x.2 + x.1

private theorem card_blockResidues_le (p s B : ℕ) :
    (blockResidues p s B).card ≤ p ^ s * (p - 1) ^ B := by
  exact card_image_le.trans (by
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ (card_avoidTop_le p B))

private theorem digit_mod_pow {p B n j : ℕ} (hj : j < B) :
    digit (n % p ^ B) p j = digit n p j := by
  unfold digit
  rw [← Nat.sub_add_cancel hj.le, pow_add, Nat.mod_mul_left_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

private theorem mem_blockResidues_of_digits {p B n s : ℕ} (hp : 2 ≤ p)
    (h : ∀ j < B, digit n p (s + j) ≠ p - 1) :
    n % p ^ (s + B) ∈ blockResidues p s B := by
  let x := n % p ^ (s + B)
  let y := x / p ^ s
  have hy : y = n / p ^ s % p ^ B := by
    dsimp [y, x]
    rw [pow_add, Nat.mod_mul_right_div_self]
  have hp0 : 0 < p := by omega
  have hYLt : y < p ^ B := hy ▸ Nat.mod_lt _ (pow_pos hp0 _)
  have hYgood (j : ℕ) (hj : j < B) : digit y p j ≠ p - 1 := by
    rw [hy, digit_mod_pow hj]
    simpa only [digit, Nat.div_div_eq_div_mul, ← pow_add] using h j hj
  refine mem_image.mpr ⟨(x % p ^ s, y), mem_product.mpr ⟨?_, ?_⟩, Nat.div_add_mod x (p ^ s)⟩
  · exact mem_range.mpr (Nat.mod_lt _ (pow_pos hp0 _))
  · exact mem_avoidTop_of_digits hp hYLt hYgood

private theorem exists_block_if_supply_small {p n B K : ℕ} (hp : p.Prime) (hB : 0 < B)
    (hSupply : n.centralBinom.factorization p < K) :
    ∃ i ∈ range K, ∀ j < B, digit n p (i * B + j) ≠ p - 1 := by
  classical
  by_contra! no
  have hit (i : Fin K) : ∃ j, j < B ∧ digit n p (i.val * B + j) = p - 1 :=
    no _ (mem_range.mpr i.isLt)
  choose f hf hHit using hit
  let g (i : Fin K) := i.val * B + f i
  have hCard : (univ : Finset (Fin K)).card ≤
      ((range (K * B)).filter fun j => digit n p j = p - 1).card := by
    apply card_le_card_of_injOn g
    · intro i _
      have hEnd := Nat.mul_le_mul_right B (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hEnd
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [g]; have := hf i; omega), hHit i⟩
    · intro i _ j _ hEq
      have hg (l : Fin K) : g l / B = l.val := by
        dsimp [g]
        rw [Nat.mul_comm l.val, Nat.mul_add_div hB, Nat.div_eq_of_lt (hf l), Nat.add_zero]
      exact Fin.ext ((hg i).symm.trans ((congrArg (fun m => m / B) hEq).trans (hg j)))
  have hS := hCard.trans (top_digit_count_le_supply hp n (K * B))
  simp only [card_univ, Fintype.card_fin] at hS
  exact (not_le_of_gt hSupply) hS

private theorem card_periodic_le (R : Finset ℕ) (M N : ℕ) :
    ((range N).filter fun n => n % M ∈ R).card ≤ (N / M + 1) * R.card := by
  rw [← card_range (n := N / M + 1), ← card_product]
  apply card_le_card_of_injOn (fun n : ℕ => (n / M, n % M))
  · intro n hn
    obtain ⟨hn, hR⟩ := mem_filter.mp hn
    have hq := Nat.div_le_div_right (c := M) (Nat.le_of_lt (mem_range.mp hn))
    exact mem_product.mpr ⟨mem_range.mpr (by
      change n / M < N / M + 1
      omega), hR⟩
  · intro n _ m _ h
    rw [← Nat.div_add_mod n M, ← Nat.div_add_mod m M, Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]

private theorem scaled_card_periodic_le (R : Finset ℕ) {M N C : ℕ}
    (hN : M ≤ N) (hR : 2 * C * R.card ≤ M) :
    C * ((range N).filter fun n => n % M ∈ R).card ≤ N := by
  have hh := Nat.mul_le_mul_left (2 * C) (card_periodic_le R M N)
  have ht := Nat.mul_le_mul_left (N / M + 1) hR
  have hu := Nat.div_mul_le_self N M
  have hUpper : (N / M + 1) * M ≤ 2 * N := by
    rw [Nat.add_mul, one_mul]
    omega
  have hh' : 2 * (C * ((range N).filter fun n => n % M ∈ R).card) ≤
      (N / M + 1) * (2 * C * R.card) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
  exact Nat.le_of_mul_le_mul_left (hh'.trans (ht.trans hUpper)) (by decide)

private theorem linear_pow_le (u B : ℕ) : (B + u) * u ^ B ≤ u * (u + 1) ^ B := by
  induction B with
  | zero => simp
  | succ b ih =>
    have h : (b + 1 + u) * u ≤ (b + u) * (u + 1) := by
      nlinarith only [Nat.zero_le b]
    calc
      _ = ((b + 1 + u) * u) * u ^ b := by rw [pow_succ']; ring
      _ ≤ ((b + u) * (u + 1)) * u ^ b := Nat.mul_le_mul_right _ h
      _ = ((b + u) * u ^ b) * (u + 1) := by ring
      _ ≤ (u * (u + 1) ^ b) * (u + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem eventually_small_supply {p : ℕ} (hp : p.Prime) (K C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L,
      C * ((range N).filter fun n => n.centralBinom.factorization p < K).card ≤ N := by
  classical
  let B := 2 * C * K * (p - 1) + 1
  have hB : 0 < B := Nat.succ_pos _
  have hp' : 0 < p - 1 := by have := hp.two_le; omega
  have hPower : 2 * C * K * (p - 1) ^ B ≤ p ^ B := by
    have hLp := linear_pow_le (p - 1) B
    rw [show p - 1 + 1 = p by have := hp.two_le; omega] at hLp
    have hB' : 2 * C * K * (p - 1) ≤ B + (p - 1) := by dsimp [B]; omega
    have h := (Nat.mul_le_mul_right ((p - 1)^B) hB').trans hLp
    have h' : (p - 1) * (2 * C * K * (p - 1) ^ B) ≤ (p - 1) * p^B := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
    exact Nat.le_of_mul_le_mul_left h' hp'
  let E (N i : ℕ) := (range N).filter fun n => n % p ^ (i * B + B) ∈ blockResidues p (i * B) B
  refine ⟨p ^ (K * B), fun N hN => ?_⟩
  have hSub : ((range N).filter fun n => n.centralBinom.factorization p < K) ⊆ (range K).biUnion (E N) := by
    intro n hn
    obtain ⟨hnR, hnS⟩ := mem_filter.mp hn
    obtain ⟨i, hi, hd⟩ := exists_block_if_supply_small hp hB hnS
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hnR, mem_blockResidues_of_digits hp.two_le hd⟩⟩
  have hScale i (hi : i ∈ range K) : (C * K) * (E N i).card ≤ N := by
    apply scaled_card_periodic_le _
    · apply le_trans (b := p ^ (K * B)) _ hN
      have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt (mem_range.mp hi))
      rw [Nat.succ_mul] at h
      exact Nat.pow_le_pow_right hp.pos h
    · calc
        _ ≤ 2 * (C * K) * (p ^ (i * B) * (p - 1) ^ B) :=
          Nat.mul_le_mul_left _ (card_blockResidues_le _ _ _)
        _ = p ^ (i * B) * (2 * C * K * (p - 1) ^ B) := by ring
        _ ≤ p ^ (i * B) * p ^ B := Nat.mul_le_mul_left _ hPower
        _ = _ := (pow_add _ _ _).symm
  by_cases hK : K = 0
  · simp [hK]
  have hsum : (C * K) * ((range K).biUnion (E N)).card ≤ K * N := by
    calc
      _ ≤ (C * K) * ∑ i ∈ range K, (E N i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range K, (C * K) * (E N i).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ range K, N := sum_le_sum hScale
      _ = _ := by simp
  have hfinal : K * (C * ((range K).biUnion (E N)).card) ≤ K * N := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsum
  exact (Nat.mul_le_mul_left _ (card_le_card hSub)).trans
    (Nat.le_of_mul_le_mul_left hfinal (Nat.pos_of_ne_zero hK))

private theorem eventually_large_demand {p : ℕ} (hp : p.Prime) (W C : ℕ) :
    ∃ K L : ℕ, ∀ N ≥ L,
      C * ((range N).filter fun n => W * K < (n.descFactorial W).factorization p).card ≤ N := by
  classical
  let K := 2 * C * W + W + 1
  have hBig : K < p ^ K :=
    (show K < 2 ^ K from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le K)
  have hWK : W ≤ K := by dsimp [K]; omega
  have hCK : 2 * C * W ≤ K := by dsimp [K]; omega
  refine ⟨K, p ^ K, fun N hN => ?_⟩
  have hSub : ((range N).filter fun n => W * K < (n.descFactorial W).factorization p) ⊆
      ((range N).filter fun n => n % p ^ K ∈ range W) := by
    intro n hn
    obtain ⟨hnR, hBigDem⟩ := mem_filter.mp hn
    have hWn : W ≤ n := by
      by_contra! h
      simp [Nat.descFactorial_of_lt h] at hBigDem
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod
      (fun i hi => (Nat.sub_pos_of_lt ((mem_range.mp hi).trans_le hWn)).ne'),
      Finsupp.finsetSum_apply] at hBigDem
    have hHit : ∃ i ∈ range W, K < (n-i).factorization p := by
      by_contra! hNone
      have h := sum_le_card_nsmul (range W) (fun i => (n-i).factorization p) K hNone
      simp only [card_range, nsmul_eq_mul] at h
      exact (not_lt_of_ge h) hBigDem
    obtain ⟨i, hi, hiV⟩ := hHit
    have hiW := mem_range.mp hi
    have hiLT := hiW.trans_le hWn
    have hiD := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hiLT).ne').mpr hiV.le
    have hMod : i % p ^ K = n % p ^ K := Nat.modEq_of_dvd' hiLT.le hiD
    rw [Nat.mod_eq_of_lt (hiW.trans_le (hWK.trans hBig.le))] at hMod
    exact mem_filter.mpr ⟨hnR, hMod ▸ hi⟩
  refine (Nat.mul_le_mul_left C (card_le_card hSub)).trans
    (scaled_card_periodic_le (range W) hN ?_)
  rw [card_range]
  exact hCK.trans hBig.le

private theorem eventually_fixed_prime {p : ℕ} (hp : p.Prime) (W C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter fun n =>
      n.centralBinom.factorization p < (n.descFactorial W).factorization p).card ≤ N := by
  classical
  obtain ⟨K, L₁, hDemand⟩ := eventually_large_demand hp W (2 * C)
  obtain ⟨L₂, hSupply⟩ := eventually_small_supply hp (W * K) (2 * C)
  refine ⟨max L₁ L₂, fun N hN => ?_⟩
  let S := (range N).filter fun n => n.centralBinom.factorization p < W * K
  let D := (range N).filter fun n => W * K < (n.descFactorial W).factorization p
  let F := (range N).filter fun n => n.centralBinom.factorization p < (n.descFactorial W).factorization p
  have hin : F ⊆ S ∪ D := by
    intro n hn
    obtain ⟨hnR, hnLt⟩ := mem_filter.mp hn
    by_cases hd : W * K < (n.descFactorial W).factorization p
    · exact mem_union_right _ (mem_filter.mpr ⟨hnR, hd⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnR, by omega⟩)
  have hsum := Nat.mul_le_mul_left (2 * C) ((card_le_card hin).trans (card_union_le S D))
  rw [Nat.mul_add, Nat.mul_assoc] at hsum
  have hs : 2 * C * S.card ≤ N := hSupply N ((le_max_right _ _).trans hN)
  have hd : 2 * C * D.card ≤ N := hDemand N ((le_max_left _ _).trans hN)
  change C * F.card ≤ N
  omega

/-- For any fixed window width and finite prime set, the endpoints failing
any of those prime comparisons have density zero. The estimate uses only
finite residue counts and Kummer's carry formula. -/
theorem finite_prime_failures_density_zero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (W C : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter fun n => ∃ p ∈ P,
      n.centralBinom.factorization p < (n.descFactorial W).factorization p).card ≤ N := by
  classical
  by_cases hEmpty : P = ∅
  · subst P
    exact ⟨0, by simp⟩
  have hEach (p : ℕ) (hp : p ∈ P) := eventually_fixed_prime (hP p hp) W (C * P.card)
  choose L hL using hEach
  -- The witness function can depend on the membership proof.
  let cutoff (p : ℕ) := if hp : p ∈ P then L p hp else 0
  refine ⟨P.sup cutoff, fun N hN => ?_⟩
  let F (p : ℕ) := (range N).filter fun n =>
    n.centralBinom.factorization p < (n.descFactorial W).factorization p
  have hSub : ((range N).filter fun n => ∃ p ∈ P,
      n.centralBinom.factorization p < (n.descFactorial W).factorization p) ⊆ P.biUnion F := by
    intro n hn
    obtain ⟨hnR, p, hp, hbad⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hnR, hbad⟩⟩
  have hTotal : (C * P.card) * (P.biUnion F).card ≤ P.card * N := by
    calc
      _ ≤ (C * P.card) * ∑ p ∈ P, (F p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, (C * P.card) * (F p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ P, N := by
        apply sum_le_sum
        intro p hp
        have h := (Finset.le_sup (s := P) (f := cutoff) hp).trans hN
        exact hL p hp N (by simpa [cutoff, hp] using h)
      _ = _ := by simp
  have hScaled : P.card * (C * (P.biUnion F).card) ≤ P.card * N := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hTotal
  exact (Nat.mul_le_mul_left _ (card_le_card hSub)).trans
    (Nat.le_of_mul_le_mul_left hScaled (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)))


end Erdos396SmallPrimeDensity

namespace MovingWindow
open Finset
open OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3 (H1 divisor_offset square_offset square_cover)

/-- Without a base-p carry no digit lies in the upper half of the digit alphabet. -/
theorem low_digit {n p : ℕ} (hp : p.Prime) (no : ¬p ∣ n.centralBinom) (j : ℕ) :
    n/p^j%p < (p+1)/2 := by
  by_contra! big
  have hzero : n.centralBinom.factorization p=0 :=
    by by_contra nz; exact no (Nat.dvd_of_factorization_pos nz)
  let B:=Nat.log p (n+n)+j+2
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (show Nat.log p (n+n)<B by dsimp [B];omega)] at hzero
  have partialSum:=Nat.div_mul_le_self (n%p^(j+1)) (p^j)
  have eq : n%p^(j+1)/p^j=n/p^j%p := by rw [pow_succ,Nat.mod_mul_right_div_self]
  rw [eq] at partialSum
  have h := Nat.mul_le_mul_right (p^j) (show p ≤ n/p^j%p+n/p^j%p by omega)
  rw [←pow_succ',Nat.add_mul] at h
  have mem : j+1 ∈ (Ico 1 B).filter (fun i => p^i ≤ n%p^i+n%p^i) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by dsimp [B];omega⟩,by omega⟩
  have := card_pos.mpr ⟨_,mem⟩
  omega

def halfWords (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | h+1 => (range ((p+1)/2) ×ˢ halfWords p h).image (fun u => p*u.2+u.1)

theorem word_count (p h : ℕ) : (halfWords p h).card ≤ ((p+1)/2)^h := by
  induction h with
  | zero => simp [halfWords]
  | succ h ih =>
    rw [halfWords,pow_succ']
    exact card_image_le.trans (by rw [card_product,card_range];exact Nat.mul_le_mul_left _ ih)

theorem word_mod {p : ℕ} (hp : 0 < p) (h x : ℕ)
    (digits : ∀ j < h, x/p^j%p < (p+1)/2) : x%p^h ∈ halfWords p h := by
  induction h generalizing x with
  | zero => simp [halfWords,Nat.mod_one]
  | succ h ih =>
    have hd : x%p < (p+1)/2 := by simpa using digits 0 (Nat.succ_pos _)
    have hq : x/p%p^h ∈ halfWords p h := ih (x/p) (fun j hj => by
      simpa only [Nat.div_div_eq_div_mul, ←pow_succ'] using digits (j+1) (by omega))
    apply mem_image.mpr
    refine ⟨(x%p,x/p%p^h),mem_product.mpr ⟨mem_range.mpr hd,hq⟩,?_⟩
    have eq:=Nat.div_add_mod (x%p^(h+1)) p
    rw [show p^(h+1)=p*p^h by rw [pow_succ'],Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right ..)] at eq
    simpa only [pow_succ'] using eq

/-- Count endpoints n < N in residue class i for which doubling has no
carry. The last incomplete block of base-p words costs at most a factor two. -/
theorem no_carry_count (N p i h : ℕ) (hp : p.Prime) (hi : i < p)
    (fits : p^h ≤ N/p) :
    let F:=(range N).filter (fun n => n%p=i ∧ ¬p ∣ n.centralBinom)
    F.card * 3^h ≤ 2*(N/p)*2^h := by
  classical
  intro F
  let M:=N/p
  let Q:=M/p^h
  have ph : 0 < p^h := pow_pos hp.pos _
  have qpos : 0 < Q := (Nat.div_pos fits ph)
  let box:=range (Q+1) ×ˢ halfWords p h
  have cover : F ⊆ box.image (fun z => p*(p^h*z.1+z.2)+i) := by
    intro n hn
    obtain ⟨hn,res,no⟩:=mem_filter.mp hn
    let m:=n/p
    have mM : m ≤ M := Nat.div_le_div_right (mem_range.mp hn).le
    have mem:=word_mod hp.pos h m (fun j _ => by
      simpa only [m,Nat.div_div_eq_div_mul,←pow_succ'] using low_digit hp no (j+1))
    apply mem_image.mpr
    refine ⟨(m/p^h,m%p^h),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right mM)),mem⟩,?_⟩
    change p*(p^h*(m/p^h)+m%p^h)+i=n
    rw [Nat.div_add_mod,←res]
    exact Nat.div_add_mod n p
  have card : F.card ≤ (Q+1)*((p+1)/2)^h := calc
    _ ≤ box.card := (card_le_card cover).trans card_image_le
    _ ≤ _ := by rw [show box.card=(Q+1)*(halfWords p h).card by simp [box]]
                exact Nat.mul_le_mul_left _ (word_count ..)
  have ratio : 3*((p+1)/2) ≤ 2*p := by
    have:=hp.two_le
    omega
  have powRatio:=Nat.pow_le_pow_left ratio h
  rw [mul_pow,mul_pow] at powRatio
  have qM : Q*p^h ≤ M := Nat.div_mul_le_self M (p^h)
  calc
    _ ≤ ((Q+1)*((p+1)/2)^h)*3^h := Nat.mul_le_mul_right _ card
    _ = (Q+1)*(3^h*((p+1)/2)^h) := by ring
    _ ≤ (Q+1)*(2^h*p^h) := Nat.mul_le_mul_left _ powRatio
    _ ≤ 2*M*2^h := by
      have a:=Nat.mul_le_mul_right (2^h*p^h) (show Q+1 ≤ 2*Q by omega)
      have b:=Nat.mul_le_mul_right (2*2^h) qM
      nlinarith only [a,b]

/-- The first term of Legendre's factorial valuation formula. -/
theorem first_factorial_term (N p : ℕ) (hp : p.Prime) : N/p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N+2 by omega)]
  simpa only [pow_one] using (single_le_sum (f:=fun i => N/p^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p N+2) from mem_Ico.mpr ⟨le_rfl,by omega⟩))

/-- A factorial supplies the needed logarithmic prime weight without any
asymptotic prime counting theorem. -/
theorem prime_weight (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ N) :
    (∑ p ∈ P, (N/p)*(Nat.log 2 p+1)) ≤ 2*N*(Nat.log 2 N+1) := by
  have positive (p : ℕ) (hp : p ∈ P) : 1 ≤ Nat.log 2 p :=
    Nat.le_log_of_pow_le (by decide) (by simpa using (hP p hp).1.two_le)
  have sub : P ⊆ N.factorial.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1,Nat.dvd_factorial (hP p hp).1.pos (hP p hp).2,N.factorial_ne_zero⟩
  have power : 2^(∑ p ∈ P, (N/p)*Nat.log 2 p) ≤ 2^(N*(Nat.log 2 N+1)) := calc
    _ = ∏ p ∈ P, (2^(Nat.log 2 p))^(N/p) := by
      simp_rw [←pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ ∏ p ∈ P, p^(N.factorial.factorization p) := by
      apply prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (hP p hp).1.ne_zero) _).trans
        (Nat.pow_le_pow_right (hP p hp).1.pos (first_factorial_term N p (hP p hp).1))
    _ ≤ ∏ p ∈ N.factorial.primeFactors, p^(N.factorial.factorization p) :=
      prod_le_prod_of_subset_of_one_le' sub (fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
    _ = N.factorial := (Nat.prod_primeFactors_pow_factorization N.factorial_ne_zero).symm
    _ ≤ N^N := Nat.factorial_le_pow N
    _ ≤ (2^(Nat.log 2 N+1))^N := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _
    _ = _ := by rw [←pow_mul,Nat.mul_comm]
  have bound : (∑ p ∈ P, (N/p)*Nat.log 2 p) ≤ N*(Nat.log 2 N+1) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp power
  calc
    _ ≤ ∑ p ∈ P, 2*((N/p)*Nat.log 2 p) := sum_le_sum (fun p hp => by
      have := Nat.mul_le_mul_left (N/p) (show Nat.log 2 p+1 ≤ 2*Nat.log 2 p by have:=positive p hp;omega)
      nlinarith only [this])
    _ = 2 * ∑ p ∈ P, (N/p)*Nat.log 2 p := (mul_sum ..).symm
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 bound

/-- Exponential decay of the fraction of words with no carry absorbs
the logarithmic prime weight and the requested reciprocal density. -/
theorem decay (h : ℕ) (hh : 64 ≤ h) : 1024*(h+2)^2*2^h ≤ 3^h := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have step : 2*(h+1+2)^2 ≤ 3*(h+2)^2 := by nlinarith
    calc
      _ = (1024*2^h)*(2*(h+1+2)^2) := by rw [pow_succ];ring
      _ ≤ (1024*2^h)*(3*(h+2)^2) := Nat.mul_le_mul_left _ step
      _ = 3*(1024*(h+2)^2*2^h) := by ring
      _ ≤ 3^(h+1) := by simpa only [pow_succ'] using Nat.mul_le_mul_left 3 ih

theorem per_prime_bound {N p i d : ℕ} (hd : 66 ≤ d) (hp : p.Prime) (hi : i < p) (fits : p^d ≤ N) :
    let F:=(range N).filter (fun n => n%p=i ∧ ¬p ∣ n.centralBinom)
    (512*d*(Nat.log 2 N+1))*F.card ≤ (N/p)*(Nat.log 2 p+1) := by
  intro F
  let M:=N/p
  let h:=Nat.log p M
  have dp : 0 < d := by omega
  have e : p^(d-1)*p=p^d := by rw [←pow_succ,Nat.sub_add_cancel dp]
  have g : p^(d-1) ≤ M := (Nat.le_div_iff_mul_le hp.pos).mpr (e ▸ fits)
  have hlow : d-1 ≤ h := Nat.le_log_of_pow_le hp.one_lt g
  have pos := pow_pos hp.pos (d-1)
  have hM : M ≠ 0 := by omega
  have upper : N < p^(h+2) := by
    have t := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_pow_succ_log_self hp.one_lt M)
    simpa only [pow_succ (n:=h+1)] using t
  let Lp:=Nat.log 2 p+1
  let LN:=Nat.log 2 N+1
  have length : LN ≤ (h+2)*Lp := by
    have pp : p ≤ 2^Lp := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
    have hi2 : N < 2^((h+2)*Lp) := calc
      N < p^(h+2) := upper
      _ ≤ (2^Lp)^(h+2) := Nat.pow_le_pow_left pp _
      _ = _ := by rw [←pow_mul,Nat.mul_comm]
    apply Nat.succ_le_of_lt
    by_contra! fail
    exact (Nat.not_lt_of_ge (Nat.pow_le_of_le_log (by have := pow_pos hp.pos d;omega) fail)) hi2
  have word:=no_carry_count N p i h hp hi (Nat.pow_log_le_self p hM)
  change F.card*3^h ≤ 2*M*2^h at word
  have poly : 1024*d*(h+2)*2^h ≤ 3^h := calc
    _ ≤ 1024*(h+2)^2*2^h := by
      have := Nat.mul_le_mul_right (1024*(h+2)*2^h) (show d ≤ h+2 by omega)
      nlinarith only [this]
    _ ≤ _ := decay h (by omega)
  have bound : 512*d*(h+2)*F.card ≤ M := by
    have z : (1024*d*(h+2)*F.card)*2^h ≤ (2*M)*2^h := calc
      _ = F.card*(1024*d*(h+2)*2^h) := by ring
      _ ≤ F.card*3^h := Nat.mul_le_mul_left _ poly
      _ ≤ _ := word
    have z' := Nat.le_of_mul_le_mul_right z (by positivity)
    nlinarith only [z']
  calc
    _ ≤ (512*d*((h+2)*Lp))*F.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ length)
    _ = (512*d*(h+2)*F.card)*Lp := by ring
    _ ≤ M*Lp := Nat.mul_le_mul_right _ bound

/-- First-order failures for all primes between a fixed bound and N^(1/d)
are estimated together, with a constant independent of N and of the bound. -/
theorem medium_cover (N T d : ℕ) (hd : 66 ≤ d) (hT : 18 ≤ T) :
    ∃ E : Finset ℕ, (6*d)*E.card ≤ N ∧ ∀ n < N, 18 ≤ n →
      ∀ p : ℕ, p.Prime → T < p → p^d ≤ N → p ∣ n.descFactorial 18 →
        ¬p ∣ n.centralBinom → n ∈ E := by
  classical
  let P:=(range (N+1)).filter (fun p => p.Prime ∧ T<p ∧ p^d ≤ N)
  let F:=fun i p : ℕ => (range N).filter (fun n => n%p=i ∧ ¬p ∣ n.centralBinom)
  let E:=fun i : ℕ => P.biUnion (F i)
  let l:=Nat.log 2 N+1
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ N := by
    obtain ⟨hm,hp,_,_⟩:=mem_filter.mp hp
    exact ⟨hp,Nat.le_of_lt_succ (mem_range.mp hm)⟩
  have budget i (hi : i ∈ range 18) : 256*d*(E i).card ≤ N := by
    have sumB : (512*d*l)*(E i).card ≤ 2*N*l := calc
      _ ≤ (512*d*l)*(∑ p ∈ P, (F i p).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, (512*d*l)*(F i p).card := mul_sum .. 
      _ ≤ ∑ p ∈ P, (N/p)*(Nat.log 2 p+1) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,hp,lower,cut⟩:=mem_filter.mp hp
        exact per_prime_bound hd hp (by have := mem_range.mp hi;omega) cut
      _ ≤ _ := prime_weight N P pp
    have eq : (512*d*(E i).card)*l=(512*d*l)*(E i).card := by ring
    have z:=Nat.le_of_mul_le_mul_right (eq ▸ sumB) (by dsimp [l];omega)
    nlinarith only [z]
  refine ⟨(range 18).biUnion E,?_,?_⟩
  · have h : (256*d)*((range 18).biUnion E).card ≤ 18*N := calc
      _ ≤ (256*d)*(∑ i ∈ range 18, (E i).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range 18, (256*d)*(E i).card := mul_sum ..
      _ ≤ ∑ _i ∈ range 18, N := sum_le_sum budget
      _ = _ := by simp
    nlinarith only [h,Nat.zero_le (d*((range 18).biUnion E).card)]
  · intro n hn h18 p hp large cut divides no
    obtain ⟨i,hi,dv⟩:=divisor_offset hp 18 divides
    obtain ⟨v,eq⟩:=dv
    have residue : n%p=i := by
      rw [show n=i+p*v by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have pN:= (Nat.le_self_pow (by omega : d ≠ 0) p).trans cut
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,large,cut⟩,mem_filter.mpr ⟨mem_range.mpr hn,residue,no⟩⟩⟩

/-- Uniform rarity of valuation failures below the power cutoff in a
descending product of eighteen factors. -/
theorem moving_cutoff : H1 := by
  classical
  refine ⟨66,?_⟩
  intro d hd
  let T:=108*d
  let P:=(range (T+1)).filter Nat.Prime
  obtain ⟨L,fixed⟩:=Erdos396SmallPrimeDensity.finite_prime_failures_density_zero P
    (fun _ h => (mem_filter.mp h).2) 18 (6*d)
  refine ⟨L,?_⟩
  intro N hL
  let A:=(range N).filter (fun n => ∃ p ∈ P, n.centralBinom.factorization p < (n.descFactorial 18).factorization p)
  have aBound : (6*d)*A.card ≤ N := fixed N hL
  obtain ⟨B,bBound,medium⟩:=medium_cover N T d hd (by dsimp [T];omega)
  obtain ⟨E,cap,squares⟩:=square_cover N T 18 (by dsimp [T];omega)
  have eBound : (6*d)*E.card ≤ N := calc
    _ ≤ (6*d)*(18*(N/T)) := Nat.mul_le_mul_left _ cap
    _ = N/T*T := by dsimp [T];ring
    _ ≤ N := Nat.div_mul_le_self .. 
  let Bad:=(range N).filter (fun n => 18 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
    n.centralBinom.factorization p < (n.descFactorial 18).factorization p)
  change (2*d)*Bad.card ≤ N
  have sub : Bad ⊆ (A ∪ B) ∪ E := by
    intro n hn
    obtain ⟨hn,h18,p,hp,cut,fail⟩:=mem_filter.mp hn
    have nN:=mem_range.mp hn
    by_cases small : p ≤ T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨hn,p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,fail⟩))
    have nz := (Nat.descFactorial_pos.mpr h18).ne'
    have dv : p ∣ n.descFactorial 18 := Nat.dvd_of_factorization_pos (by omega)
    by_cases missing : ¬p ∣ n.centralBinom
    · exact mem_union_left _ (mem_union_right _ (medium n nN h18 p hp (by omega) cut dv missing))
    have given := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' (not_not.mp missing)
    have need : p^2 ∣ n.descFactorial 18 := (hp.pow_dvd_iff_le_factorization nz).mpr (by omega)
    obtain ⟨i,hi,sq⟩:=square_offset hp 18 h18 (by dsimp [T] at small;omega) need
    exact mem_union_right _ (squares n nN h18 i hi p (by omega) sq)
  have cards : Bad.card ≤ A.card+B.card+E.card :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have total:=Nat.mul_le_mul_left (6*d) cards
  simp only [Nat.mul_add,Nat.mul_assoc] at total aBound bBound eBound ⊢
  omega

end MovingWindow

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.H1 := MovingWindow.moving_cutoff
