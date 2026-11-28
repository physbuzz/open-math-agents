import Mathlib
/-!
A uniform tail weight for possible terminal simple primes in a unitary-perfect
number with sole repeated odd prime 257. This sharpens the fixed-leaf mass
estimates in the assigned branch by allowing the frontier K to increase.
The shell counting results also apply to any base z at least 2^b.
Credit: @physbuzz. -/
namespace UnitaryLeaves
open Finset

/-- Once the exponent of z is given, a dyadic interval allows only one
power of 2 multiplying it. -/
theorem fixed_odd_power {a b c k : ℕ}
    (ha : 2^k ≤ 2^a*c) (ha' : 2^a*c < 2^(k+1))
    (hb : 2^k ≤ 2^b*c) (hb' : 2^b*c < 2^(k+1)) : a=b := by
  have upper (a b : ℕ) (lo : 2^k ≤ 2^a*c) (up : 2^b*c < 2^(k+1)) : b ≤ a := by
    by_contra! h
    have bigger:=Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ b by omega))
    rw [pow_succ 2 a,pow_succ 2 k] at *
    nlinarith
  exact Nat.le_antisymm (upper b a hb ha') (upper a b ha hb')

theorem shell_card {z b k : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+1)) :
    b*Q.card ≤ k+b := by
  classical
  choose i j eq using (fun q : Q => shape q.val q.property)
  have bound (q : Q) : b*j q ≤ k := by
    have small : 2^(b*j q) < 2^(k+1) := calc
      _ = (2^b)^(j q) := pow_mul .. 
      _ ≤ z^(j q) := Nat.pow_le_pow_left hz _
      _ ≤ 2^(i q)*z^(j q) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = q.val+1 := (eq q).symm
      _ < _ := hi q q.property
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp small)
  let f : Q → Fin (k/b+1) := fun q => ⟨j q,Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le hb).mpr (by simpa only [Nat.mul_comm] using bound q))⟩
  have inj : Function.Injective f := by
    intro q r e
    have ej : j q=j r := congrArg Fin.val e
    have Lq:=lo q q.property
    have Lr:=lo r r.property
    have Uq:=hi q q.property
    have Ur:=hi r r.property
    rw [eq q,ej] at Lq Uq
    rw [eq r] at Lr Ur
    have ei:=fixed_odd_power Lq Uq Lr Ur
    apply Subtype.ext
    have er:=eq r
    have eq':=eq q
    rw [ej,ei,←er] at eq'
    omega
  have size : Q.card ≤ k/b+1 := by simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  have scaled:=Nat.mul_le_mul_right b size
  have rem:=Nat.div_mul_le_self k b
  nlinarith only [scaled,rem]

/-- The reciprocal mass in one shell. -/
theorem shell_weight {z b k : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+1)) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ ((k:ℚ)+b)/2^k := by
  have count:=shell_card hb hz Q shape lo hi
  have m : (∑ q ∈ Q, (1:ℚ)/((q:ℚ)+1)) ≤ (Q.card:ℚ)/2^k := calc
    _ ≤ ∑ _q ∈ Q, (1:ℚ)/2^k := sum_le_sum (fun q hq => by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast lo q hq)
    _ = _ := by simp [div_eq_mul_inv]
  have bq : 0 ≤ (b:ℚ) := by positivity
  have scale:=mul_le_mul_of_nonneg_left m bq
  have cap : (b:ℚ)*Q.card ≤ k+b := by exact_mod_cast count
  calc
    _ ≤ b*((Q.card:ℚ)/2^k) := scale
    _ = ((b:ℚ)*Q.card)/2^k := by ring
    _ ≤ _ := div_le_div_of_nonneg_right cap (by positivity)


/-- Exact geometric majorant; the estimate is uniform in the upper shell. -/
theorem dyadic_partial {z b : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (l k : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+l)) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2*((k:ℚ)+b+1)/2^k := by
  induction l generalizing k Q with
  | zero =>
    have empty : Q=∅ := eq_empty_iff_forall_notMem.mpr (fun q h =>
      (not_lt_of_ge (lo q h)) (by simpa using hi q h))
    rw [empty,sum_empty,mul_zero]
    positivity
  | succ l ih =>
    classical
    let L:=Q.filter (fun q => q+1<2^(k+1))
    let H:=Q.filter (fun q => ¬q+1<2^(k+1))
    have low:=shell_weight hb hz L (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => lo q (mem_filter.mp h).1) (fun q h => (mem_filter.mp h).2)
    have high:=ih (k+1) H (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => le_of_not_gt (mem_filter.mp h).2)
      (fun q h => by simpa only [show k+1+l=k+(l+1) by omega] using hi q (mem_filter.mp h).1)
    have total := sum_filter_add_sum_filter_not (s:=Q) (p:=fun q => q+1<2^(k+1))
      (f:=fun q => (1:ℚ)/((q:ℚ)+1))
    change (∑ q ∈ L, (1:ℚ)/((q:ℚ)+1)) + (∑ q ∈ H, (1:ℚ)/((q:ℚ)+1)) = _ at total
    rw [←total,mul_add]
    apply (add_le_add low high).trans
    apply le_of_eq
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem dyadic_tail {z b : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (k : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j) (lo : ∀ q ∈ Q, 2^k ≤ q+1) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2*((k:ℚ)+b+1)/2^k := by
  apply dyadic_partial hb hz (Q.sup (fun q => q+2)) k Q shape lo
  intro q h
  have sup:=le_sup (f:=fun q : ℕ => q+2) h
  have strict:=Nat.lt_two_pow_self (n:=k+Q.sup (fun q => q+2))
  omega

/-- Union bound for products, with no assumption that the total is small. -/
theorem union_product (Q : Finset ℕ) (u : ℕ → ℚ) (bounds : ∀ q ∈ Q, 0 ≤ u q ∧ u q ≤ 1) :
    1-(∑ q ∈ Q, u q) ≤ ∏ q ∈ Q, (1-u q) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q Q nq ih =>
    obtain ⟨zero,one⟩:=bounds q (mem_insert_self ..)
    have small := mul_le_mul_of_nonneg_left (ih (fun r h => bounds r (mem_insert_of_mem h))) (by linarith : 0 ≤ 1-u q)
    have pos : 0 ≤ ∑ r ∈ Q, u r := sum_nonneg (fun r h => (bounds r (mem_insert_of_mem h)).1)
    simp only [sum_insert nq,prod_insert nq]
    nlinarith only [small,mul_nonneg zero pos]

theorem mass257 (K : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*257^j)
    (lo : ∀ q ∈ Q, 2^K ≤ q+1) (oddSize : ∀ q ∈ Q, 2 ≤ q)
    (good : (K:ℚ)+9 < 2*2^K) :
    (∏ q ∈ Q, ((q:ℚ)+1)/(q-1)) ≤ (2*2^K)/(2*2^K-((K:ℚ)+9)) := by
  let u:=fun q : ℕ => (2:ℚ)/((q:ℚ)+1)
  have sum:=dyadic_tail (b:=8) (by decide) (by decide : 2^8 ≤ 257) K Q shape lo
  have lower:=union_product Q u (fun q h => by
    have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
    dsimp [u]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩)
  have form : (∑ q ∈ Q, u q)=2*(∑ q ∈ Q, 1/((q:ℚ)+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    dsimp [u];ring
  rw [form] at lower
  have denom : (0:ℚ) < 2*2^K := by positivity
  have room : 0 < 2*2^K-((K:ℚ)+9) := by linarith
  have main : (2*2^K-((K:ℚ)+9))/(2*2^K) ≤ ∏ q ∈ Q, (1-u q) := by
    apply le_trans _ lower
    apply (div_le_iff₀ denom).mpr
    have s := (le_div_iff₀ (by positivity)).mp sum
    norm_num only [Nat.cast_ofNat] at s
    nlinarith only [s]
  have inv : (∏ q ∈ Q, (1-u q))*(∏ q ∈ Q, ((q:ℚ)+1)/(q-1))=1 := by
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
    dsimp [u]
    field_simp [show (q:ℚ)-1 ≠ 0 by linarith]
    ring
  have nonneg : 0 ≤ ∏ q ∈ Q, ((q:ℚ)+1)/(q-1) :=
    prod_nonneg (fun q h => by have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
                               exact div_nonneg (by positivity) (by linarith))
  have both:=mul_le_mul_of_nonneg_right main nonneg
  rw [inv] at both
  apply (le_div_iff₀ room).mpr
  calc
    _ = ((2*2^K-((K:ℚ)+9))/(2*2^K)*(∏ q ∈ Q, ((q:ℚ)+1)/(q-1)))*(2*2^K) := by field_simp
    _ ≤ 1*(2*2^K) := mul_le_mul_of_nonneg_right both denom.le
    _ = _ := one_mul _


end UnitaryLeaves
#print axioms UnitaryLeaves.mass257
