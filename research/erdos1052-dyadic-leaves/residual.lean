import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
/-!
# The 223 family with repeated prime 257

For an even unitary-perfect number whose only repeated odd prime is 257,
let P be its simple odd prime divisors. Suppose the exponent of 257 is even,
256 ≤ v₂(n), and {3,5,7,19,31,223} ⊆ P. Then P contains 607 or it
contains both 991 and 1783. These alternatives are disjoint.

The path bound uses the ancestor's Graham path estimate and an explicit
dyadic sum for leaves with q+1 = 2^i 257^j. Thirty candidate primes cover
the interval up to 131072. Finite rational inequalities eliminate the
remaining prefix possibilities. All computations are kernel-reduced.

Credits: @Jakeybakeypants isolated the six-prime residual and the two
example branches. @ayutaz proved the stronger 1024-divisibility sieve.
The subproduct lemmas are from @aroth01's 5²/23 proof. The path machinery
and prime-ownership facts are from the imported Left to Solve reduction.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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

namespace UnitaryLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B)

theorem two_prime_shape (n : ℕ) (hn : 0 < n)
    (h : ∀ p, p.Prime → p ∣ n → p=2 ∨ p=257) : ∃ i j : ℕ, n=2^i*257^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact ⟨0,0,by simp [one]⟩
    let p:=n.minFac
    have prime : p.Prime := Nat.minFac_prime one
    have dvd : p ∣ n := Nat.minFac_dvd n
    let k:=n/p
    have eqn : k*p=n := Nat.div_mul_cancel dvd
    have pos : 0<k := Nat.div_pos (Nat.le_of_dvd hn dvd) prime.pos
    obtain ⟨i,j,hij⟩:=ih k (Nat.div_lt_self hn prime.one_lt) pos
      (fun r hr rd => h r hr (rd.trans ⟨p,eqn.symm⟩))
    rcases h p prime dvd with hp|hp
    · exact ⟨i+1,j,by rw [←eqn,hij,hp,pow_succ]; ring⟩
    · exact ⟨i,j+1,by rw [←eqn,hij,hp,pow_succ]; ring⟩

/-- Unknown primes lie on disjoint paths. Each path either reaches a free
small prime or terminates at a dyadically sparse, 257-smooth successor. -/
theorem frontier (P S F : Finset ℕ) (N K : ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q≠2)
    (closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P)
    (unique : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ∀ r ∈ P, c ∣ q+1 → c ∣ r+1 → q=r)
    (small : ∀ q ∈ P, q ∉ S → N ≤ q)
    (free : ∀ q ∈ P, q ∉ S → ∀ c ∈ P, c ∈ S → c ∣ q+1 → c ∈ F)
    (hN : 2 ≤ N) (hK : 2^K ≤ N+1) (good : (K:ℚ)+9 < 2*2^K) :
    (∏ q ∈ P.filter (fun q => q ∉ S), (1+1/(q:ℚ))) ≤
      (((N:ℚ)+1)/(N-1))^F.card * ((2*2^K)/(2*2^K-((K:ℚ)+9))) := by
  classical
  obtain ⟨g,hg⟩:=exists_child ({257}:Finset ℕ)
  let U:=P.filter (fun q => q ∉ S)
  let R:=U.filter (fun q => g q ∉ U)
  let β:=fun q : ℕ => ((q:ℚ)+1)/(q-1)
  have up {q} (hq : q ∈ U) := (mem_filter.mp hq).1
  have outside {q} (hq : q ∈ U) := (mem_filter.mp hq).2
  have ru {q} (hq : q ∈ R) := (mem_filter.mp hq).1
  have child {q} (hq : q ∈ P) (hne : g q ≠ 1) :
      (g q).Prime ∧ g q≠2 ∧ g q≠257 ∧ g q ∈ P ∧ 2*g q ≤ q+1 := by
    obtain ⟨pr,ne2,ne⟩:=(hg q).2.2.1 hne
    have nz : g q ≠ 257 := by simpa using ne
    exact ⟨pr,ne2,nz,closure _ pr ne2 nz _ hq (hg q).1,
      two_mul_le pr ne2 (hP q hq).1 (hP q hq).2 (hg q).1⟩
  have neone {q} (hq : g q ∈ U) : g q ≠ 1 := (hP _ (up hq)).1.ne_one
  have inj {q r} (hq : q ∈ U) (hr : r ∈ U) (hne : g q ≠ 1) (eq : g q=g r) : q=r := by
    obtain ⟨pr,n2,nz,-⟩:=child (up hq) hne
    exact unique _ pr n2 nz _ (up hq) _ (up hr) (hg q).1 (eq ▸ (hg r).1)
  have path : (∏ q ∈ U, (1+1/(q:ℚ))) ≤ ∏ q ∈ R, β q := by
    apply path_bound g β U.card U rfl (fun q hq => (hP q (up hq)).1.pos)
    · intro q hq hgu
      obtain ⟨pr,-,-,-,hh⟩:=child (up hq) (neone hgu)
      have := pr.two_le
      omega
    · exact fun _ hq _ hr hgu eq => inj hq hr (neone hgu) eq
    · exact fun q hq => one_add_le_B (hP q (up hq)).1.two_le
    · intro q hq hgu
      obtain ⟨pr,-,-,-,hh⟩:=child (up hq) (neone hgu)
      exact B_step pr.two_le hh
  let A:=R.filter (fun q => g q≠1)
  let T:=R.filter (fun q => ¬g q≠1)
  have cardA : A.card ≤ F.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      obtain ⟨hr,h1⟩:=mem_filter.mp (show q ∈ A from hq)
      have cp:=(child (up (ru hr)) h1).2.2.2.1
      have cs : g q ∈ S := by
        by_contra no
        exact (mem_filter.mp hr).2 (mem_filter.mpr ⟨cp,no⟩)
      exact free q (up (ru hr)) (outside (ru hr)) _ cp cs (hg q).1
    · intro q hq r hr eq
      exact inj (ru (mem_filter.mp hq).1) (ru (mem_filter.mp hr).1) (mem_filter.mp hq).2 eq
  have posB {q} (hq : q ∈ R) : 0 ≤ β q := B_nonneg (hP _ (up (ru hq))).1.pos
  have hnq : (2:ℚ) ≤ N := by exact_mod_cast hN
  have b1 : 1 ≤ β N := by dsimp [β]; rw [le_div_iff₀ (by linarith)]; linarith
  have boundA : ∏ q ∈ A, β q ≤ (β N)^F.card := by
    calc
      _ ≤ ∏ _q ∈ A, β N := Finset.prod_le_prod (fun q h => posB (mem_filter.mp h).1)
        (fun q h => B_anti hN (small q (up (ru (mem_filter.mp h).1)) (outside (ru (mem_filter.mp h).1))))
      _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ b1 cardA
  have boundT : (∏ q ∈ T, β q) ≤ (2*2^K)/(2*2^K-((K:ℚ)+9)) := by
    apply mass257 K T _ _ _ good
    · intro q hq
      obtain ⟨hr,h1⟩:=mem_filter.mp hq
      apply two_prime_shape _ (by omega)
      intro p pr dv
      by_cases h2 : p=2
      · exact Or.inl h2
      · exact Or.inr (mem_singleton.mp ((hg q).2.1 (not_not.mp h1) p pr h2 dv))
    · intro q hq
      have hh:=small q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
      omega
    · exact fun q hq => (hP q (up (ru (mem_filter.mp hq).1))).1.two_le
  apply path.trans
  rw [←Finset.prod_filter_mul_prod_filter_not R (fun q => g q≠1) β]
  exact mul_le_mul boundA boundT (prod_nonneg fun q h => posB (mem_filter.mp h).1) (pow_nonneg (by linarith : 0 ≤ β N) _)
end UnitaryLeaves

/-! A finite upper certificate for the 257 branch of the unitary-perfect problem. -/
namespace UnitaryLeaves
open Finset

def wt (T : Finset ℕ) : ℚ := ∏ q ∈ T, (1+1/(q:ℚ))
lemma wt_mono {S T : Finset ℕ} (h : S ⊆ T) : wt S ≤ wt T := by
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun _ _ => by positivity)
    (fun x _ _ => le_add_of_nonneg_right (by positivity))

structure Kernel (P : Finset ℕ) : Prop where
  prime : ∀ q ∈ P, q.Prime ∧ q≠2 ∧ q≠257
  closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P
  unique : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ∀ r ∈ P, c ∣ q+1 → c ∣ r+1 → q=r
  square : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ¬c*c ∣ q+1
  lower : 2 ≤ (1+(1:ℚ)/2^256)^2 * wt P
  upper : wt P < 2

theorem incompatible {P W : Finset ℕ} (C : Kernel P) (hw : W ⊆ P)
    (check : 2 ≤ wt W) : False := (not_le_of_gt C.upper) (check.trans (wt_mono hw))

theorem eliminate {P G F : Finset ℕ} (C : Kernel P)
    (all : ∀ q ∈ P, q ≤ 131072 → q ∈ G)
    (free : ∀ q ∈ P, q ∉ G → ∀ c ∈ P, c ∈ G → c ∣ q+1 → c ∈ F)
    (test : (1+(1:ℚ)/2^256)^2 * (wt G *
      (((131072:ℚ)+1)/(131072-1))^F.card * ((2*2^17)/(2*2^17-(17+9)))) < 2) : False := by
  classical
  have t:=frontier P G F 131072 17 (fun q h => ⟨(C.prime q h).1,(C.prime q h).2.1⟩)
    C.closure C.unique (fun q h out => by by_contra! lt; exact out (all q h lt.le))
    free (by decide) (by decide) (by norm_num)
  have wt0 : 0 ≤ wt G := prod_nonneg (fun q _ => by positivity)
  have ts : 0 ≤ wt (P.filter (fun p => p ∉ G)) := prod_nonneg (fun q _ => by positivity)
  have pr:=Finset.prod_filter_mul_prod_filter_not P (fun q => q ∈ G) (fun q => 1+1/(q:ℚ))
  change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) = wt P at pr
  have subset : P.filter (fun p => p ∈ G) ⊆ G := fun q hq => (mem_filter.mp hq).2
  have bound:=mul_le_mul (wt_mono subset) t ts wt0
  change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) ≤ _ at bound
  rw [pr] at bound
  apply (not_le_of_gt test)
  apply C.lower.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [mul_assoc] using bound

end UnitaryLeaves

/-! Recover the certificate hypotheses directly from the unitary-perfect equation. -/
set_option maxRecDepth 8192
namespace UnitaryLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
-- From reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.
theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)



def simple257 (n : ℕ) := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257}:Finset ℕ))

theorem rat_balance (P : Finset ℕ) (a e : ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1))=2^(a+1)*257^e*∏ p ∈ P,p) :
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*wt P=2 := by
  have den : (0:ℚ)<∏ p ∈ P,(p:ℚ) := prod_pos (fun p h => by exact_mod_cast (hp p h).1.pos)
  have hcast := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hcast
  have ratio : wt P = (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p h
    have : (0:ℚ)<p := by exact_mod_cast (hp p h).1.pos
    field_simp
  rw [ratio]
  field_simp
  rw [pow_succ] at hcast
  linarith only [hcast]

theorem actual {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 256 ≤ padicValNat 2 n) (he : 32 ≤ n.factorization 257) : Kernel (simple257 n) := by
  obtain ⟨hz,hs⟩:=simple_of_unique_repeated perf.2.ne' rep
  have zpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hz,perf.2.ne'⟩
  obtain ⟨hp,E⟩:=kernel_balance_one perf zpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨s1,-,s3,-,-,s6,-⟩:=facts hp (prime_dvd_prime_pow (z:=257) (e:=n.factorization 257) (by norm_num)) E
  have hn {c : ℕ} (h : c≠257) : c ∉ ({257}:Finset ℕ) := by simpa using h
  have bal:=rat_balance _ _ _ hp E
  let x:=(1:ℚ)/2^(padicValNat 2 n)
  let y:=(1:ℚ)/257^(n.factorization 257)
  let cap:=(1:ℚ)/2^256
  change (1+x)*(1+y)*wt (simple257 n)=2 at bal
  have xp : 0<x := by dsimp [x]; positivity
  have yp : 0<y := by dsimp [y]; positivity
  have wtpos : 0<wt (simple257 n) := prod_pos (fun _ _ => by positivity)
  have xl : x ≤ cap := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have yl : y ≤ cap := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (2:ℚ)^256 ≤ 257^32 := by norm_num
      _ ≤ 257^(n.factorization 257) := pow_le_pow_right₀ (by norm_num) he
  refine ⟨fun q h => ⟨(hp q h).1,(hp q h).2,fun eq => (mem_filter.mp h).2 (mem_singleton.mpr eq)⟩,
    fun c pr ne nz => s1 c pr ne (hn nz),fun c pr ne nz => s3 c pr ne (hn nz),
    fun c pr ne nz => s6 c pr ne (hn nz),?_,?_⟩
  · change 2 ≤ (1+cap)^2*wt (simple257 n)
    apply bal.symm.le.trans
    rw [pow_two]
    apply mul_le_mul_of_nonneg_right _ wtpos.le
    exact mul_le_mul (add_le_add_right xl 1) (add_le_add_right yl 1) (by linarith only [yp]) (by linarith only [xp,xl])
  · have factor : 1<(1+x)*(1+y) := by nlinarith only [xp,yp,mul_pos xp yp]
    exact bal ▸ (by simpa only [one_mul] using (mul_lt_mul_of_pos_right factor wtpos))
end UnitaryLeaves

/-! A short form of @ayutaz's valuation sieve (team notes 197603 and
200051). Only the first four cases of the 1024-divisibility result are
needed for the finite-prime certificate. -/
set_option maxRecDepth 8192
namespace UnitaryLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)

theorem exponent_floor {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257) (even : Even (n.factorization 257)) :
    32 ≤ n.factorization 257 := by
  obtain ⟨zd,simple⟩:=simple_of_unique_repeated h.2.ne' rep
  let e:=n.factorization 257
  have positive : 2 ≤ e := ((show Nat.Prime 257 by norm_num).pow_dvd_iff_le_factorization h.2.ne').mp
    ((rep 257).mpr rfl).2.2
  have transfer {p d : ℕ} (pr : p.Prime) (div : p ∣ n) (core : d ∣ 1+p^n.factorization p)
      (odd : d.Coprime 2) : d ∣ n := by
    have member := Nat.mem_primeFactors.mpr ⟨pr,div,h.2.ne'⟩
    have all:=core.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) member)
    rw [prod_eq_two_mul h] at all
    exact odd.dvd_of_dvd_mul_left all
  have down {p d : ℕ} (pr : p.Prime) (p2 : p≠2) (pz : p≠257) (div : p ∣ n)
      (core : d ∣ 1+p) (odd : d.Coprime 2) : d ∣ n := by
    apply transfer pr div _ odd
    rwa [simple p (Nat.mem_primeFactors.mpr ⟨pr,div,h.2.ne'⟩) p2 pz,pow_one]
  have force {v d : ℕ} (class_ : e%(2*v)=v) (factor : d ∣ 1+257^v) (odd : d.Coprime 2) : d ∣ n :=
    transfer (by norm_num : Nat.Prime 257) zd (factor.trans (one_add_pow_dvd_of_odd_mul class_)) odd
  have bad {p : ℕ} (pr : p.Prime) (n2 : p≠2) (nz : p≠257) (sq : p^2 ∣ n) : False :=
    nz ((rep p).mp ⟨pr,n2,sq⟩)
  change 32 ≤ e
  by_contra! low
  obtain ⟨t,ht⟩:=even
  change e=t+t at ht
  by_cases e2 : e%4=2
  · exact bad (p:=5) (by decide) (by decide) (by decide) (force (v:=2) e2 (by decide) (by decide))
  by_cases e4 : e%8=4
  · have m:=force (v:=4) (d:=17) e4 (by decide +kernel) (by decide)
    exact bad (p:=3) (by decide) (by decide) (by decide) (down (by decide) (by decide) (by decide) m (by decide) (by decide))
  have from97 (m : 97 ∣ n) : False :=
    bad (p:=7) (by decide) (by decide) (by decide) (down (by decide) (by decide) (by decide) m (by decide) (by decide))
  by_cases e8 : e%16=8
  · have m:=force (v:=8) (d:=193) e8 (by decide +kernel) (by decide)
    exact from97 (down (by decide) (by decide) (by decide) m (by decide) (by decide))
  exact from97 (force (v:=16) (by omega) (by decide +kernel) (by decide))
end UnitaryLeaves

/-! Necessary conditions for the six specified small primes. -/
namespace UnitaryLeaves
open Finset
def seed : Finset ℕ := {3,5,7,19,31,223}

theorem small_seed {P : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) :
    ∀ q ∈ P, q ∈ seed ∨ 476 < q := by
  intro q h
  by_cases qs : q ∈ seed
  · exact Or.inl qs
  right
  by_contra! low
  apply incompatible (W:=insert q seed) C (insert_subset h sub)
  have hq : (0:ℚ)<q := by exact_mod_cast (C.prime q h).1.pos
  have w : wt seed=(262144:ℚ)/131347 := by decide +kernel
  have frac := one_div_le_one_div_of_le hq (show (q:ℚ)≤476 by exact_mod_cast low)
  calc
    (2:ℚ) ≤ (1+1/476)*((262144:ℚ)/131347) := by norm_num
    _ ≤ (1+1/(q:ℚ))*wt seed := by rw [w]; exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    _ = wt (insert q seed) := by simp only [wt,prod_insert qs]

theorem spent_seed {P : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) :
    ∀ q ∈ P, q ∉ seed → ∀ c : ℕ, c=3 ∨ c=5 ∨ c=7 → ¬c ∣ q+1 := by
  intro q hq out c choice cd
  rcases choice with rfl|rfl|rfl
  · have mem : 5 ∈ seed := by decide
    exact out ((C.unique 3 (by decide) (by decide) (by decide) q hq 5 (sub mem) cd (by decide)) ▸ mem)
  · have mem : 19 ∈ seed := by decide
    exact out ((C.unique 5 (by decide) (by decide) (by decide) q hq 19 (sub mem) cd (by decide)) ▸ mem)
  · have mem : 223 ∈ seed := by decide
    exact out ((C.unique 7 (by decide) (by decide) (by decide) q hq 223 (sub mem) cd (by decide)) ▸ mem)
end UnitaryLeaves

/-! Finite successor sieve for the 223 case. The sublist divisibility lemmas
are from @aroth01's checked proof for the repeated-prime-5 case. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace UnitaryLeaves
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

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)


def base223 : List ℕ := [3,5,7,19,31,223]
def available : List ℕ := [19,31,223,607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071]
def covered : List ℕ := 3::5::7::available

end UnitaryLeaves

namespace UnitaryLeaves
theorem ps0 : subProdsLe 131073 [] = [1] := rfl
theorem ps1 : subProdsLe 131073 [131071] = [1,131071] := by
  rw [subProdsLe,ps0]; decide +kernel
theorem ps2 : subProdsLe 131073 [126943,131071] = [1,131071,126943] := by
  rw [subProdsLe,ps1]; decide +kernel
theorem ps3 : subProdsLe 131073 [75391,126943,131071] = [1,131071,126943,75391] := by
  rw [subProdsLe,ps2]; decide +kernel
theorem ps4 : subProdsLe 131073 [63487,75391,126943,131071] = [1,131071,126943,75391,63487] := by
  rw [subProdsLe,ps3]; decide +kernel
theorem ps5 : subProdsLe 131073 [63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463] := by
  rw [subProdsLe,ps4]; decide +kernel
theorem ps6 : subProdsLe 131073 [61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441] := by
  rw [subProdsLe,ps5]; decide +kernel
theorem ps7 : subProdsLe 131073 [46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093] := by
  rw [subProdsLe,ps6]; decide +kernel
theorem ps8 : subProdsLe 131073 [37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657] := by
  rw [subProdsLe,ps7]; decide +kernel
theorem ps9 : subProdsLe 131073 [37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633] := by
  rw [subProdsLe,ps8]; decide +kernel
theorem ps10 : subProdsLe 131073 [32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887] := by
  rw [subProdsLe,ps9]; decide +kernel
theorem ps11 : subProdsLe 131073 [19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531] := by
  rw [subProdsLe,ps10]; decide +kernel
theorem ps12 : subProdsLe 131073 [19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423] := by
  rw [subProdsLe,ps11]; decide +kernel
theorem ps13 : subProdsLe 131073 [16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447] := by
  rw [subProdsLe,ps12]; decide +kernel
theorem ps14 : subProdsLe 131073 [16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381] := by
  rw [subProdsLe,ps13]; decide +kernel
theorem ps15 : subProdsLe 131073 [8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221] := by
  rw [subProdsLe,ps14]; decide +kernel
theorem ps16 : subProdsLe 131073 [8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191] := by
  rw [subProdsLe,ps15]; decide +kernel
theorem ps17 : subProdsLe 131073 [7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933] := by
  rw [subProdsLe,ps16]; decide +kernel
theorem ps18 : subProdsLe 131073 [7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927] := by
  rw [subProdsLe,ps17]; decide +kernel
theorem ps19 : subProdsLe 131073 [4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111] := by
  rw [subProdsLe,ps18]; decide +kernel
theorem ps20 : subProdsLe 131073 [3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967] := by
  rw [subProdsLe,ps19]; decide +kernel
theorem ps21 : subProdsLe 131073 [1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783] := by
  rw [subProdsLe,ps20]; decide +kernel
theorem ps22 : subProdsLe 131073 [1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213] := by
  rw [subProdsLe,ps21]; decide +kernel
theorem ps23 : subProdsLe 131073 [991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213,991] := by
  rw [subProdsLe,ps22]; decide +kernel
theorem ps24 : subProdsLe 131073 [607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213,991,607] := by
  rw [subProdsLe,ps23]; decide +kernel
theorem ps25 : subProdsLe 131073 [223,607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213,991,607,223] := by
  rw [subProdsLe,ps24]; decide +kernel
theorem ps26 : subProdsLe 131073 [31,223,607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213,991,607,223,31,127441,122977,55273,37603,30721,18817,6913] := by
  rw [subProdsLe,ps25]; decide +kernel
theorem ps27 : subProdsLe 131073 [19,31,223,607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213,991,607,223,31,127441,122977,55273,37603,30721,18817,6913,19,78109,75373,33877,23047,18829,11533,4237,589] := by
  rw [subProdsLe,ps26]; decide +kernel
end UnitaryLeaves

set_option maxRecDepth 9000
namespace UnitaryLeaves
def composites (q : ℕ) : Bool := ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 59, 71, 83, 167, 181, 257]:List ℕ).any (fun r => decide (1<r ∧ r<q) && (q%r==0))

lemma false_of_composite {q : ℕ} (hp : q.Prime) (h : composites q=true) : False := by
  obtain ⟨r,_,hr⟩:=List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
  obtain ⟨⟨hh,hlt⟩,hz⟩:=hr
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with e|e <;> omega

def testD (d : ℕ) : Bool := (List.range 18).all (fun i => (List.range 3).all (fun j =>
      let q:=2^i*257^j*d-1
      if q ≤ 131072 ∧ 476 < q ∧ q ≠ 257 ∧ q ∉ covered then composites q else true))
theorem sd1 : testD 1=true := by decide +kernel
theorem sd131071 : testD 131071=true := by decide +kernel
theorem sd126943 : testD 126943=true := by decide +kernel
theorem sd75391 : testD 75391=true := by decide +kernel
theorem sd63487 : testD 63487=true := by decide +kernel
theorem sd63463 : testD 63463=true := by decide +kernel
theorem sd61441 : testD 61441=true := by decide +kernel
theorem sd46093 : testD 46093=true := by decide +kernel
theorem sd37657 : testD 37657=true := by decide +kernel
theorem sd37633 : testD 37633=true := by decide +kernel
theorem sd32887 : testD 32887=true := by decide +kernel
theorem sd19531 : testD 19531=true := by decide +kernel
theorem sd19423 : testD 19423=true := by decide +kernel
theorem sd16447 : testD 16447=true := by decide +kernel
theorem sd16381 : testD 16381=true := by decide +kernel
theorem sd8221 : testD 8221=true := by decide +kernel
theorem sd8191 : testD 8191=true := by decide +kernel
theorem sd7933 : testD 7933=true := by decide +kernel
theorem sd7927 : testD 7927=true := by decide +kernel
theorem sd4111 : testD 4111=true := by decide +kernel
theorem sd3967 : testD 3967=true := by decide +kernel
theorem sd1783 : testD 1783=true := by decide +kernel
theorem sd1213 : testD 1213=true := by decide +kernel
theorem sd991 : testD 991=true := by decide +kernel
theorem sd607 : testD 607=true := by decide +kernel
theorem sd223 : testD 223=true := by decide +kernel
theorem sd31 : testD 31=true := by decide +kernel
theorem sd127441 : testD 127441=true := by decide +kernel
theorem sd122977 : testD 122977=true := by decide +kernel
theorem sd55273 : testD 55273=true := by decide +kernel
theorem sd37603 : testD 37603=true := by decide +kernel
theorem sd30721 : testD 30721=true := by decide +kernel
theorem sd18817 : testD 18817=true := by decide +kernel
theorem sd6913 : testD 6913=true := by decide +kernel
theorem sd19 : testD 19=true := by decide +kernel
theorem sd78109 : testD 78109=true := by decide +kernel
theorem sd75373 : testD 75373=true := by decide +kernel
theorem sd33877 : testD 33877=true := by decide +kernel
theorem sd23047 : testD 23047=true := by decide +kernel
theorem sd18829 : testD 18829=true := by decide +kernel
theorem sd11533 : testD 11533=true := by decide +kernel
theorem sd4237 : testD 4237=true := by decide +kernel
theorem sd589 : testD 589=true := by decide +kernel
theorem sieve_test : (subProdsLe 131073 available).all testD = true := by
  rw [available,ps27]
  simp only [List.all_cons,List.all_nil,sd1,sd131071,sd126943,sd75391,sd63487,sd63463,sd61441,sd46093,sd37657,sd37633,sd32887,sd19531,sd19423,sd16447,sd16381,sd8221,sd8191,sd7933,sd7927,sd4111,sd3967,sd1783,sd1213,sd991,sd607,sd223,sd31,sd127441,sd122977,sd55273,sd37603,sd30721,sd18817,sd6913,sd19,sd78109,sd75373,sd33877,sd23047,sd18829,sd11533,sd4237,sd589,Bool.and_self]

end UnitaryLeaves

set_option maxRecDepth 16000
namespace UnitaryLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
theorem cover223 {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q≠2 ∧ q≠257)
    (small : ∀ q ∈ P, q ∈ base223 ∨ 476<q)
    (spent : ∀ q ∈ P, q ∉ base223 → ∀ c, c=3 ∨ c=5 ∨ c=7 → ¬c ∣ q+1)
    (closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P)
    (square : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ¬c*c ∣ q+1) :
    ∀ q ∈ P, q ≤ 131072 → q ∈ covered := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq hB
    have pr:=(hP q hq).1
    by_cases base : q ∈ base223
    · have incl : ∀ x ∈ base223, x ∈ covered := by decide +kernel
      exact incl q base
    have lq := (small q hq).resolve_left base
    obtain ⟨i,u,hu,e1⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have u0 : u ≠ 0 := by rintro rfl; simp at e1
    obtain ⟨j,d,hd,e2⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=u) u0 257 (by decide)
    have eqn : q+1=2^i*257^j*d := by rw [e1,e2]; ring
    have dd : d ∣ q+1 := ⟨2^i*257^j,by rw [eqn]; ring⟩
    have exclusive (c : ℕ) (hcd : c ∣ d) : c≠2 ∧ c≠257 :=
      ⟨fun h => hu (by rw [e2];exact (h ▸ hcd).mul_left _),fun h => hd (h ▸ hcd)⟩
    have candidates (c : ℕ) (hc : c.Prime) (hcd : c ∣ d) : c ∈ available := by
      obtain ⟨h2,hz⟩:=exclusive c hcd
      have hcp:=hcd.trans dd
      have leq:=two_mul_le hc h2 pr (hP q hq).2.1 hcp
      have := hc.two_le
      have cv:=ih c (by omega) (closure c hc h2 hz q hq hcp) (by omega)
      change c ∈ 3::5::7::available at cv
      simp only [List.mem_cons] at cv
      rcases cv with a|a|a|a
      · exact False.elim (spent q hq base c (Or.inl a) hcp)
      · exact False.elim (spent q hq base c (Or.inr (Or.inl a)) hcp)
      · exact False.elim (spent q hq base c (Or.inr (Or.inr a)) hcp)
      · exact a
    have dt:=dvd_of_primes (D:=available.prod) (d:=d)
      (fun c hc cc => by
        obtain ⟨h2,hz⟩:=exclusive c ((Dvd.intro c rfl : c ∣ c*c).trans cc)
        exact square c hc h2 hz q hq (cc.trans dd))
      (fun c hc cd => List.dvd_prod (candidates c hc cd))
    have inD:=mem_subProdsLe 131073 available (by
        intro c hc
        simp [available] at hc
        rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) d dt
      ((Nat.le_of_dvd (by omega) dd).trans (by omega))
    have idvd : 2^i ∣ q+1 := ⟨257^j*d,by rw [eqn];ring⟩
    have jdvd : 257^j ∣ q+1 := ⟨2^i*d,by rw [eqn];ring⟩
    have ile : i<18 := by
      by_contra! hi
      have := (Nat.pow_le_pow_right (by decide : 0<2) hi).trans (Nat.le_of_dvd (by omega) idvd)
      norm_num at this
      omega
    have jle : j<3 := by
      by_contra! hj
      have := (Nat.pow_le_pow_right (by decide : 0<257) hj).trans (Nat.le_of_dvd (by omega) jdvd)
      norm_num at this
      omega
    have cert:= List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sieve_test d inD)
      i (List.mem_range.mpr ile)) j (List.mem_range.mpr jle)
    have form : 2^i*257^j*d-1=q := by omega
    by_contra no
    change (if _ then composites _ else true) = true at cert
    rw [form, if_pos ⟨hB,lq,(hP q hq).2.2,no⟩] at cert
    exact false_of_composite pr cert
end UnitaryLeaves

/-! A finite, two-sided elimination certificate in the 223 family. -/
namespace UnitaryLeaves.PrefixFast
open Finset
def nodes (l : List ℕ) (h : l.Nodup) : Finset ℕ := ⟨l,h⟩
lemma mem_nodes {l : List ℕ} {h : l.Nodup} {q : ℕ} : q ∈ nodes l h ↔ q ∈ l := Iff.rfl
def available : List ℕ := [19,31,223,607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071]
def covered : List ℕ := 3::5::7::available

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000
private def set0 : Finset ℕ := nodes [3,5,7,19,31,223,1783,3967,4111,7933,8191,8221,16381,16447,19531,32887,63463,63487,75391,126943,131071] (by decide +kernel)
private def set1 : Finset ℕ := nodes [19,31,223,1783,3967,4111,7933,8191,8221,16381,16447,19531,32887,63463,63487,75391,126943,131071] (by decide +kernel)
private def set2 : Finset ℕ := nodes [3,5,7,19,31,223,991,4111,7927,8191,8221,16381,16447,19531,131071] (by decide +kernel)
private def set3 : Finset ℕ := nodes [19,223,7927,8191,8221,16381,16447,19531,131071] (by decide +kernel)
private def set4 : Finset ℕ := nodes [3,5,7,19,31,223,991,4111,7927,8191,16381,16447,19531,32887,131071] (by decide +kernel)
private def set5 : Finset ℕ := nodes [19,223,4111,7927,8191,16381,16447,19531,32887,131071] (by decide +kernel)
private def set6 : Finset ℕ := nodes [3,5,7,19,31,223,991,4111,7927,8221,16447,19531,32887,131071] (by decide +kernel)
private def set7 : Finset ℕ := nodes [19,223,4111,7927,8221,16447,19531,32887,131071] (by decide +kernel)
private def set8 : Finset ℕ := nodes [3,5,7,19,31,223,991,4111,8191,8221,16381,16447,19531,32887,37657,131071] (by decide +kernel)
private def set9 : Finset ℕ := nodes [19,223,991,4111,8191,8221,16381,16447,19531,32887,37657,131071] (by decide +kernel)
private def set10 : Finset ℕ := nodes [3,5,7,19,31,223,991,7927,8191,16381,16447,19531,37657,131071] (by decide +kernel)
private def set11 : Finset ℕ := nodes [19,223,991,7927,8191,16381,16447,19531,37657,131071] (by decide +kernel)
private def set12 : Finset ℕ := nodes [3,5,7,19,31,223,3967,4111,7933,8191,8221,16381,16447,19531,32887,63463,63487,75391,126943,131071] (by decide +kernel)
private def set13 : Finset ℕ := nodes [19,31,223,3967,4111,7933,8191,8221,16381,16447,19531,32887,63463,63487,75391,126943,131071] (by decide +kernel)
theorem c1 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (n607 : 607 ∉ P) (n991 : 991 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n7927 (p7927 : 7927 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 7927 p7927 (by decide)
    exact n991 p991
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n37657 (p37657 : 37657 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 37657 p37657 (by decide)
    exact n991 p991
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 61441 p61441 (by decide)
    exact n991 p991
  apply eliminate (G:=set0) (F:=set1) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · exact False.elim (n991 hq)
    · exact False.elim (n1213 hq)
    · decide
    · decide
    · decide
    · exact False.elim (n7927 hq)
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · decide
    · exact False.elim (n37633 hq)
    · exact False.elim (n37657 hq)
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · decide
    · decide
    · decide
    · decide
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set0)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set0)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set0)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c7 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (p7927 : 7927 ∈ P) (p8191 : 8191 ∈ P) (p8221 : 8221 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n3967 (p3967 : 3967 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n7933 (p7933 : 7933 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n32887 (p32887 : 32887 ∈ P) : False := by
    have bad := C.unique 4111 (by norm_num) (by decide) (by decide) 32887 p32887 8221 p8221 (by decide) (by decide)
    omega
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n37657 (p37657 : 37657 ∈ P) : False := by
    have bad := C.unique 991 (by norm_num) (by decide) (by decide) 37657 p37657 7927 p7927 (by decide) (by decide)
    omega
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 61441 p61441 991 p991 (by decide) (by decide)
    omega
  have n63463 (p63463 : 63463 ∈ P) : False := by
    have p7933 := C.closure 7933 (by norm_num) (by decide) (by decide) 63463 p63463 (by decide)
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n63487 (p63487 : 63487 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 63487 p63487 991 p991 (by decide) (by decide)
    omega
  have n75391 (p75391 : 75391 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 75391 p75391 991 p991 (by decide) (by decide)
    omega
  have n126943 (p126943 : 126943 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 126943 p126943 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  apply eliminate (G:=set2) (F:=set3) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · decide
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · exact False.elim (n3967 hq)
    · decide
    · decide
    · exact False.elim (n7933 hq)
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · exact False.elim (n32887 hq)
    · exact False.elim (n37633 hq)
    · exact False.elim (n37657 hq)
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · exact False.elim (n63463 hq)
    · exact False.elim (n63487 hq)
    · exact False.elim (n75391 hq)
    · exact False.elim (n126943 hq)
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set2)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set2)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set2)))
    · decide
    · have eq := C.unique 31 (by norm_num) (by decide) (by decide) q hq 991 p991 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 991 ∈ set2)))
    · decide
    · have eq := C.unique 991 (by norm_num) (by decide) (by decide) q hq 7927 p7927 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 7927 ∈ set2)))
    · have eq := C.unique 4111 (by norm_num) (by decide) (by decide) q hq 8221 p8221 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 8221 ∈ set2)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c8 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (p7927 : 7927 ∈ P) (p8191 : 8191 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) (n8221 : 8221 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n3967 (p3967 : 3967 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n7933 (p7933 : 7933 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n37657 (p37657 : 37657 ∈ P) : False := by
    have bad := C.unique 991 (by norm_num) (by decide) (by decide) 37657 p37657 7927 p7927 (by decide) (by decide)
    omega
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 61441 p61441 991 p991 (by decide) (by decide)
    omega
  have n63463 (p63463 : 63463 ∈ P) : False := by
    have p7933 := C.closure 7933 (by norm_num) (by decide) (by decide) 63463 p63463 (by decide)
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n63487 (p63487 : 63487 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 63487 p63487 991 p991 (by decide) (by decide)
    omega
  have n75391 (p75391 : 75391 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 75391 p75391 991 p991 (by decide) (by decide)
    omega
  have n126943 (p126943 : 126943 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 126943 p126943 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  apply eliminate (G:=set4) (F:=set5) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · decide
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · exact False.elim (n3967 hq)
    · decide
    · decide
    · exact False.elim (n7933 hq)
    · decide
    · exact False.elim (n8221 hq)
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · decide
    · exact False.elim (n37633 hq)
    · exact False.elim (n37657 hq)
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · exact False.elim (n63463 hq)
    · exact False.elim (n63487 hq)
    · exact False.elim (n75391 hq)
    · exact False.elim (n126943 hq)
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set4)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set4)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set4)))
    · decide
    · have eq := C.unique 31 (by norm_num) (by decide) (by decide) q hq 991 p991 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 991 ∈ set4)))
    · decide
    · have eq := C.unique 991 (by norm_num) (by decide) (by decide) q hq 7927 p7927 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 7927 ∈ set4)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c6 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (p7927 : 7927 ∈ P) (p8191 : 8191 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  by_cases p8221 : 8221 ∈ P
  · have _root_mem := p8221
    exact c7 C cv p3 p5 p7 p19 p31 p223 p991 p4111 p7927 p8191 p8221 n607 n1783
  · exact c8 C cv p3 p5 p7 p19 p31 p223 p991 p4111 p7927 p8191 n607 n1783 p8221

theorem c9 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (p7927 : 7927 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) (n8191 : 8191 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n3967 (p3967 : 3967 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n7933 (p7933 : 7933 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n16381 (p16381 : 16381 ∈ P) : False := by
    have p8191 := C.closure 8191 (by norm_num) (by decide) (by decide) 16381 p16381 (by decide)
    exact n8191 p8191
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n37657 (p37657 : 37657 ∈ P) : False := by
    have bad := C.unique 991 (by norm_num) (by decide) (by decide) 37657 p37657 7927 p7927 (by decide) (by decide)
    omega
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 61441 p61441 991 p991 (by decide) (by decide)
    omega
  have n63463 (p63463 : 63463 ∈ P) : False := by
    have p7933 := C.closure 7933 (by norm_num) (by decide) (by decide) 63463 p63463 (by decide)
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n63487 (p63487 : 63487 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 63487 p63487 991 p991 (by decide) (by decide)
    omega
  have n75391 (p75391 : 75391 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 75391 p75391 991 p991 (by decide) (by decide)
    omega
  have n126943 (p126943 : 126943 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 126943 p126943 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  apply eliminate (G:=set6) (F:=set7) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · decide
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · exact False.elim (n3967 hq)
    · decide
    · decide
    · exact False.elim (n7933 hq)
    · exact False.elim (n8191 hq)
    · decide
    · exact False.elim (n16381 hq)
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · decide
    · exact False.elim (n37633 hq)
    · exact False.elim (n37657 hq)
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · exact False.elim (n63463 hq)
    · exact False.elim (n63487 hq)
    · exact False.elim (n75391 hq)
    · exact False.elim (n126943 hq)
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set6)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set6)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set6)))
    · decide
    · have eq := C.unique 31 (by norm_num) (by decide) (by decide) q hq 991 p991 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 991 ∈ set6)))
    · decide
    · have eq := C.unique 991 (by norm_num) (by decide) (by decide) q hq 7927 p7927 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 7927 ∈ set6)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c5 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (p7927 : 7927 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  by_cases p8191 : 8191 ∈ P
  · have _root_mem := p8191
    exact c6 C cv p3 p5 p7 p19 p31 p223 p991 p4111 p7927 p8191 n607 n1783
  · exact c9 C cv p3 p5 p7 p19 p31 p223 p991 p4111 p7927 n607 n1783 p8191

theorem c10 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) (n7927 : 7927 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n3967 (p3967 : 3967 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n7933 (p7933 : 7933 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 61441 p61441 991 p991 (by decide) (by decide)
    omega
  have n63463 (p63463 : 63463 ∈ P) : False := by
    have p7933 := C.closure 7933 (by norm_num) (by decide) (by decide) 63463 p63463 (by decide)
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n63487 (p63487 : 63487 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 63487 p63487 991 p991 (by decide) (by decide)
    omega
  have n75391 (p75391 : 75391 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 75391 p75391 991 p991 (by decide) (by decide)
    omega
  have n126943 (p126943 : 126943 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 126943 p126943 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  apply eliminate (G:=set8) (F:=set9) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · decide
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · exact False.elim (n3967 hq)
    · decide
    · exact False.elim (n7927 hq)
    · exact False.elim (n7933 hq)
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · decide
    · exact False.elim (n37633 hq)
    · decide
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · exact False.elim (n63463 hq)
    · exact False.elim (n63487 hq)
    · exact False.elim (n75391 hq)
    · exact False.elim (n126943 hq)
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set8)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set8)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set8)))
    · decide
    · have eq := C.unique 31 (by norm_num) (by decide) (by decide) q hq 991 p991 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 991 ∈ set8)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c4 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  by_cases p7927 : 7927 ∈ P
  · have _root_mem := p7927
    exact c5 C cv p3 p5 p7 p19 p31 p223 p991 p4111 p7927 n607 n1783
  · exact c10 C cv p3 p5 p7 p19 p31 p223 p991 p4111 n607 n1783 p7927

theorem c11 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) (n4111 : 4111 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n3967 (p3967 : 3967 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n7933 (p7933 : 7933 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n8221 (p8221 : 8221 ∈ P) : False := by
    have p4111 := C.closure 4111 (by norm_num) (by decide) (by decide) 8221 p8221 (by decide)
    exact n4111 p4111
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n32887 (p32887 : 32887 ∈ P) : False := by
    have p4111 := C.closure 4111 (by norm_num) (by decide) (by decide) 32887 p32887 (by decide)
    exact n4111 p4111
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 61441 p61441 991 p991 (by decide) (by decide)
    omega
  have n63463 (p63463 : 63463 ∈ P) : False := by
    have p7933 := C.closure 7933 (by norm_num) (by decide) (by decide) 63463 p63463 (by decide)
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n63487 (p63487 : 63487 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 63487 p63487 991 p991 (by decide) (by decide)
    omega
  have n75391 (p75391 : 75391 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 75391 p75391 991 p991 (by decide) (by decide)
    omega
  have n126943 (p126943 : 126943 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 126943 p126943 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  apply eliminate (G:=set10) (F:=set11) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · decide
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · exact False.elim (n3967 hq)
    · exact False.elim (n4111 hq)
    · decide
    · exact False.elim (n7933 hq)
    · decide
    · exact False.elim (n8221 hq)
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · exact False.elim (n32887 hq)
    · exact False.elim (n37633 hq)
    · decide
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · exact False.elim (n63463 hq)
    · exact False.elim (n63487 hq)
    · exact False.elim (n75391 hq)
    · exact False.elim (n126943 hq)
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set10)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set10)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set10)))
    · decide
    · have eq := C.unique 31 (by norm_num) (by decide) (by decide) q hq 991 p991 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 991 ∈ set10)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c3 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  by_cases p4111 : 4111 ∈ P
  · have _root_mem := p4111
    exact c4 C cv p3 p5 p7 p19 p31 p223 p991 p4111 n607 n1783
  · exact c11 C cv p3 p5 p7 p19 p31 p223 p991 n607 n1783 p4111

theorem c12 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (n607 : 607 ∉ P) (n991 : 991 ∉ P) (n1783 : 1783 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n7927 (p7927 : 7927 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 7927 p7927 (by decide)
    exact n991 p991
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n37657 (p37657 : 37657 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 37657 p37657 (by decide)
    exact n991 p991
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 61441 p61441 (by decide)
    exact n991 p991
  apply eliminate (G:=set12) (F:=set13) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · exact False.elim (n991 hq)
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · decide
    · decide
    · exact False.elim (n7927 hq)
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · decide
    · exact False.elim (n37633 hq)
    · exact False.elim (n37657 hq)
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · decide
    · decide
    · decide
    · decide
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set12)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set12)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set12)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c2 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  by_cases p991 : 991 ∈ P
  · have _root_mem := p991
    exact c3 C cv p3 p5 p7 p19 p31 p223 p991 n607 n1783
  · exact c12 C cv p3 p5 p7 p19 p31 p223 n607 p991 n1783
end UnitaryLeaves.PrefixFast

/-! The two necessary alternatives for the 223 family. -/
namespace UnitaryLeaves
open Finset

theorem seed_iff (q : ℕ) : q ∈ seed ↔ q ∈ base223 := by
  simp [seed,base223]

theorem finite_cover {P : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) :
    ∀ q ∈ P, q ≤ 131072 → q ∈ covered := by
  apply cover223 C.prime _ _ C.closure C.square
  · intro q hq
    exact (small_seed C sub q hq).imp_left (seed_iff q).mp
  · intro q hq out
    exact spent_seed C sub q hq (fun mem => out ((seed_iff q).mp mem))

/-- The two possibilities are disjoint since their combined abundancy exceeds two. -/
theorem residual_alternatives {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 256 ≤ padicValNat 2 n) (he : 32 ≤ n.factorization 257) (sub : seed ⊆ simple257 n) :
    (607 ∈ simple257 n ∨ (991 ∈ simple257 n ∧ 1783 ∈ simple257 n)) ∧
    ¬(607 ∈ simple257 n ∧ 991 ∈ simple257 n ∧ 1783 ∈ simple257 n) := by
  let C:=actual perf rep ha he
  have cv:=finite_cover C sub
  have h3:=sub (show 3 ∈ seed by decide)
  have h5:=sub (show 5 ∈ seed by decide)
  have h7:=sub (show 7 ∈ seed by decide)
  have h19:=sub (show 19 ∈ seed by decide)
  have h31:=sub (show 31 ∈ seed by decide)
  have h223:=sub (show 223 ∈ seed by decide)
  constructor
  · by_cases p : 607 ∈ simple257 n
    · exact Or.inl p
    right
    constructor
    · by_contra nope
      exact PrefixFast.c1 C cv h3 h5 h7 h19 h31 h223 p nope
    · by_contra nope
      exact PrefixFast.c2 C cv h3 h5 h7 h19 h31 h223 p nope
  · rintro ⟨p,r,s⟩
    exact incompatible (W:=({3,5,7,19,31,223,607,991,1783}:Finset ℕ)) C (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide +kernel)

end UnitaryLeaves

theorem UnitaryLeaves.even_residual {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 256 ≤ padicValNat 2 n) (even : Even (n.factorization 257))
    (sub : UnitaryLeaves.seed ⊆ UnitaryLeaves.simple257 n) :
    (607 ∈ UnitaryLeaves.simple257 n ∨ (991 ∈ UnitaryLeaves.simple257 n ∧ 1783 ∈ UnitaryLeaves.simple257 n)) ∧
    ¬(607 ∈ UnitaryLeaves.simple257 n ∧ 991 ∈ UnitaryLeaves.simple257 n ∧ 1783 ∈ UnitaryLeaves.simple257 n) :=
  UnitaryLeaves.residual_alternatives perf rep ha (UnitaryLeaves.exponent_floor perf rep even) sub
#print axioms UnitaryLeaves.even_residual
