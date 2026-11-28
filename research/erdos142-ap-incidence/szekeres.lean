import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-! The proposed cardinality in Ahmed–Dybizbański–Snevily (2013),
Conjecture 3, is exceeded by Behrend's classical construction. -/
namespace SzekeresComparison
open Finset

theorem roth_le_extremum (k N : ℕ) (hk : 3 ≤ k) :
    rothNumberNat N ≤ Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨S,hS,hc,hfree⟩ := rothNumberNat_spec N
  let T := S.image Nat.succ
  have hsub : T ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨by omega,mem_range.mp (hS hu)⟩
  have hT : (T : Set ℕ).IsAPOfLengthFree k := by
    rintro U hU ⟨a,d,hcard,hterms⟩
    by_contra! hk'
    have term (j : ℕ) (hj : j < k) : a+j*d ∈ T := by
      apply hU
      rw [hterms]
      exact ⟨j,by exact_mod_cast hj,by simp⟩
    have ha := term 0 (by omega)
    have hb := term 1 (by omega)
    have hc' := term 2 (by omega)
    obtain ⟨x,hx,ex⟩ := mem_image.mp ha
    obtain ⟨y,hy,ey⟩ := mem_image.mp hb
    obtain ⟨z,hz,ez⟩ := mem_image.mp hc'
    simp at ex ey ez
    have he := threeAPFree_iff_eq_right.mp hfree hx hy hz (by omega)
    have hd : d = 0 := by omega
    subst d
    have hsingle : U = {a} := by
      rw [hterms]
      ext v
      simp only [smul_zero,add_zero,Set.mem_ofPred_eq,Set.mem_singleton_iff]
      constructor
      · rintro ⟨j,_,rfl⟩; rfl
      · rintro rfl; exact ⟨0,by exact_mod_cast (show 0 < k by omega),rfl⟩
    rw [hsingle] at hcard
    simp at hcard
    have : (1 : ℕ) = k := by exact_mod_cast hcard
    omega
  have hcard : T.card = rothNumberNat N := by
    simpa [T,card_image_of_injective _ Nat.succ_injective] using hc
  rw [←hcard]
  apply le_csSup (s := {Finset.card A | (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
      (_ : (A : Set ℕ).IsAPOfLengthFree k)})
  · refine ⟨N,?_⟩
    rintro b ⟨A,hA,_,rfl⟩
    simpa using card_le_card hA
  · exact ⟨T,hsub,hT,rfl⟩

theorem two_binomial_terms (a k : ℕ) :
    a^(k+1)+(k+1)*a^k ≤ (a+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (a^(k+1)+(k+1)*a^k)*(a+1) := by
        simp only [pow_succ]
        nlinarith [Nat.zero_le ((k+1)*a^k)]
      _ ≤ _ := by simpa only [pow_succ (a+1) (k+1)] using Nat.mul_le_mul_right (a+1) ih

theorem choose_digits (a : ℕ) : 4*a^(3*a+1) ≤ (a+1)^(3*a+1) := by
  apply le_trans _ (two_binomial_terms a (3*a))
  rw [pow_succ]
  nlinarith [Nat.zero_le (a^(3*a))]

theorem square_le_two_pow (m : ℕ) (hm : 4 ≤ m) : m*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; nlinarith [Nat.mul_le_mul_left m hm]

theorem sphere_count (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    d^m ≤ rothNumberNat ((2*d-1)^m) * (m*d^2) := by
  have h := Behrend.bound_aux' m d
  have hpos : (0 : ℝ) < ((m*d^2 : ℕ) : ℝ) := by positivity
  exact_mod_cast (div_le_iff₀ hpos).mp h

def paperLength (p i t : ℕ) := ((i*(p-1)-1)*p^t+1)/(p-1)

/-- A lower bound on the interval length, retaining one digit of slack. -/
theorem previous_power_le (p i t : ℕ) (hp : 3 ≤ p) (hi : 0 < i) :
    p^t ≤ paperLength p i (t+1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mpr
  have hA : 1 ≤ i*(p-1)-1 := by
    have := Nat.mul_le_mul (show 1 ≤ i by omega) (show 2 ≤ p-1 by omega)
    omega
  calc
    p^t*(p-1) ≤ p^t*p := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (i*(p-1)-1)*p^(t+1)+1 := by
      rw [←pow_succ]
      have := Nat.mul_le_mul_right (p^(t+1)) hA
      omega

/-- One block of the classical sphere construction, with explicit numerical
conditions that can also be checked for individual parameters. -/
theorem block_beats {k N a s i m r : ℕ}
    (hk : 3 ≤ k) (ha : 1 ≤ a) (hr : r < s)
    (hN : (2*(2*a^s)-1)^m ≤ N)
    (hm : 4 ≤ m) (hbig : i*a^s*(2*a^s)^2 < m) :
    i*a^(s*m+r+1) < Set.IsAPOfLengthFree.maxCard k N := by
  let B := a^s
  let d := 2*B
  have hB : 0 < B := pow_pos (by omega) _
  have hd : 0 < d := by dsimp [d]; omega
  have hscale : i*B*(m*d^2) < 2^m := by
    calc i*B*(m*d^2) = (i*B*d^2)*m := by ring
      _ < m*m := Nat.mul_lt_mul_of_pos_right hbig (by omega)
      _ ≤ _ := square_le_two_pow m hm
  have he : i*B^(m+1)*(m*d^2) < d^m := by
    have hv := Nat.mul_lt_mul_of_pos_right hscale (pow_pos hB m)
    calc
      i*B^(m+1)*(m*d^2) = i*B*(m*d^2)*B^m := by rw [pow_succ]; ring
      _ < 2^m*B^m := hv
      _ = d^m := (mul_pow 2 B m).symm
  have hmid : i*B^(m+1) < rothNumberNat ((2*d-1)^m) := by
    by_contra! h
    have hupper := Nat.mul_le_mul_right (m*d^2) h
    have hlow := sphere_count d m hd (by omega)
    omega
  calc
    i*a^(s*m+r+1) ≤ i*a^(s*(m+1)) := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by omega)
      rw [Nat.mul_succ]; omega
    _ = i*B^(m+1) := by rw [pow_mul]
    _ < _ := hmid.trans_le ((rothNumberNat.monotone hN).trans (roth_le_extremum k N hk))

/-- For each fixed p and i the displayed extremal cardinality in Conjecture 3
eventually falls strictly below the true maximum. The theorem does not need
primality, or the proposed upper restriction on i. -/
theorem eventually_exceeds (p i : ℕ) (hp : 3 ≤ p) (hi : 0 < i) :
    ∃ M : ℕ, ∀ t ≥ M,
      i*(p-1)^t < Set.IsAPOfLengthFree.maxCard p (paperLength p i t) := by
  let a := p-1
  let s := 3*a+1
  let C := max 4 (i*a^s*(2*a^s)^2+1)
  refine ⟨s*C+1,?_⟩
  intro t ht
  have hs : 0 < s := Nat.zero_lt_succ _
  have ha : 1 ≤ a := by dsimp [a]; omega
  let m := (t-1)/s
  let r := (t-1)%s
  have hr : r < s := Nat.mod_lt _ hs
  have he : t = s*m+r+1 := by
    have hv := Nat.div_add_mod (t-1) s
    change s*m+r = t-1 at hv
    omega
  have hC : C ≤ m := (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; omega)
  have hm : 4 ≤ m := le_trans (Nat.le_max_left ..) hC
  have hbig : i*a^s*(2*a^s)^2 < m := by
    have := (Nat.le_max_right 4 (i*a^s*(2*a^s)^2+1)).trans hC
    omega
  have hb : 2*(2*a^s)-1 ≤ p^s := by
    have hx := choose_digits a
    have heq : a+1 = p := by dsimp [a]; omega
    change 4*a^s ≤ (a+1)^s at hx
    rw [heq] at hx
    omega
  have hN : (2*(2*a^s)-1)^m ≤ paperLength p i t := by
    calc (2*(2*a^s)-1)^m ≤ (p^s)^m := Nat.pow_le_pow_left hb m
      _ = p^(s*m) := (pow_mul p s m).symm
      _ ≤ p^(s*m+r) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ paperLength p i (s*m+r+1) := previous_power_le p i _ hp hi
      _ = _ := congrArg (paperLength p i) he.symm
  have result := block_beats (i := i) hp ha hr hN hm hbig
  simpa only [←he] using result

/-- A numerical sphere certificate uses two integer comparisons. -/
theorem finite_certificate (k N m d v : ℕ) (hk : 3 ≤ k) (hd : 0 < d) (hm : 0 < m)
    (hsize : (2*d-1)^m ≤ N) (hcount : v*(m*d^2) < d^m) :
    v < Set.IsAPOfLengthFree.maxCard k N := by
  have hr : v < rothNumberNat ((2*d-1)^m) := by
    by_contra! hh
    have hu := Nat.mul_le_mul_right (m*d^2) hh
    have hl := sphere_count d m hd hm
    omega
  exact hr.trans_le ((rothNumberNat.monotone hsize).trans (roth_le_extremum k N hk))

/-- Specific counterexamples with i=1. The source conjecture already predicts
the wrong cardinality at these exponents. Smaller counterexamples may exist. -/
theorem five_counterexample : 4^200 < Set.IsAPOfLengthFree.maxCard 5 (paperLength 5 1 200) :=
  finite_certificate 5 _ 28 48658 _ (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem seven_counterexample : 6^490 < Set.IsAPOfLengthFree.maxCard 7 (paperLength 7 1 490) :=
  finite_certificate 7 _ 50 95355813 _ (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

end SzekeresComparison

#print axioms SzekeresComparison.eventually_exceeds

#print axioms SzekeresComparison.five_counterexample
#print axioms SzekeresComparison.seven_counterexample
