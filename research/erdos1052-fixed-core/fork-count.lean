import Mathlib
/-!
# The number of forks in a fixed-core unitary-perfect support

Every extra child above the first consumes one terminal, after subtracting
the number of roots. Partition the terminals into m pure-power shifts and
b other shifts. Then m(m+1) ≤ 2(a+1) and 3^b ≤ c. The size of a single
branching prime remains open. The two-terminal payment argument is from
@ChristFollower873461 (desk note 209271), the unique-consumer forest from
@aroth01, and the finite squarefree-product lemma from upstream PR 42421.
-/

namespace FixedForks
open Finset
def kids (S : Finset ℕ) (q : ℕ) := S.filter fun p => p ∣ q+1
def tips (S : Finset ℕ) := S.filter fun q => (kids S q).card = 0
def excess (S : Finset ℕ) := ∑ q ∈ S, ((kids S q).card - 1)

theorem forest_budget (S : Finset ℕ) (un : ∀ x ∈ S, ∀ q ∈ S, ∀ r ∈ S,
    x ∣ q+1 → x ∣ r+1 → q=r) :
    excess S + (S \ S.biUnion (kids S)).card = (tips S).card := by
  classical
  have sub : S.biUnion (kids S) ⊆ S := by
    intro x hx
    obtain ⟨q,hq,hx⟩:=mem_biUnion.mp hx
    exact (mem_filter.mp hx).1
  have dis : (S : Set ℕ).PairwiseDisjoint (kids S) := by
    intro q hq r hr ne
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (un x (mem_filter.mp hx).1 q hq r hr (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have count:=Finset.card_biUnion dis
  have roots:=Finset.card_sdiff_add_card_eq_card sub
  have loc (q : ℕ) : (kids S q).card + (if (kids S q).card=0 then 1 else 0) =
      ((kids S q).card-1) + 1 := by split <;> omega
  have sum:=Finset.sum_congr (s₁:=S) rfl (fun q _ => loc q)
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at sum
  have ind : (∑ q ∈ S, if (kids S q).card=0 then 1 else 0) = (tips S).card := by simp [tips]
  unfold excess
  omega

def oddShift (q : ℕ) := ordCompl[2] (1+q)
theorem payment {c a u : ℕ} {S T : Finset ℕ} (hs : ∀ z ∈ S, z.Prime)
    (bal : u * (∏ z ∈ S, (1+z)) = (2*(2^a*c))*(∏ z ∈ S,z))
    (sub : T ⊆ S) (leaf : ∀ q ∈ T, ∀ z ∈ S, ¬z ∣ 1+q) :
    (∏ q ∈ T, oddShift q) ∣ c := by
  classical
  let m:=∏ q ∈ T, oddShift q
  have extract : (∏ q ∈ T, (1+q)) ∣ ∏ q ∈ S, (1+q) := Finset.prod_dvd_prod_of_subset _ _ _ sub
  have dm : m ∣ ∏ q ∈ T, (1+q) := Finset.prod_dvd_prod_of_dvd _ _ (fun q _ => Nat.ordCompl_dvd _ _)
  have all : m ∣ (2*(2^a*c))*(∏ z ∈ S,z) := bal ▸ (dm.trans extract).mul_left u
  have cop : m.Coprime (∏ z ∈ S,z) := by
    apply Nat.Coprime.prod_right
    intro w hw
    apply Nat.Coprime.symm
    rw [(hs w hw).coprime_iff_not_dvd]
    intro dvd
    obtain ⟨q,hq,dq⟩ := (Prime.dvd_finsetProd_iff (hs w hw).prime _).mp dvd
    exact leaf q hq w hw (dq.trans (Nat.ordCompl_dvd _ _))
  have h2 : m.Coprime 2 := by
    apply Nat.Coprime.prod_left
    intro q _
    exact (Nat.coprime_ordCompl Nat.prime_two (by omega : 1+q ≠ 0)).symm
  exact (h2.pow_right a).dvd_of_dvd_mul_left
    (h2.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right all))

end FixedForks


namespace FixedForks
open Finset
theorem triangular (s : Finset ℕ) (pos : ∀ x ∈ s, 0<x) :
    s.card*(s.card+1) ≤ 2 * ∑ x ∈ s,x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    have ha : a ∉ s := fun h => (lt a h).false
    have h0 : 0<a := pos a (mem_insert_self ..)
    have sub : s ⊆ Finset.Ico 1 a := fun x hx => mem_Ico.mpr
      ⟨pos x (mem_insert_of_mem hx),lt x hx⟩
    have bound:=card_le_card sub
    simp only [Nat.card_Ico] at bound
    have h := ih (fun x hx => pos x (mem_insert_of_mem hx))
    rw [card_insert_of_notMem ha,sum_insert ha]
    have gap : s.card+1 ≤ a := by omega
    nlinarith

def exp2 (q : ℕ) := (1+q).factorization 2
def pureTips (S : Finset ℕ) := (tips S).filter (fun q => oddShift q=1)
def paidTips (S : Finset ℕ) := (tips S).filter (fun q => oddShift q≠1)

theorem pure_eq {S : Finset ℕ} {q : ℕ} (hq : q ∈ pureTips S) :
    2^exp2 q = 1+q := by
  have h := (mem_filter.mp hq).2
  have eq := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  change 2^exp2 q * oddShift q = 1+q at eq
  simpa only [h,mul_one] using eq

theorem pure_tri {S : Finset ℕ} (odd : ∀ q ∈ S, Odd q) :
    (pureTips S).card*((pureTips S).card+1) ≤ 2*∑ q ∈ S,exp2 q := by
  let T:=pureTips S
  have sub : T ⊆ S := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have inj : Set.InjOn exp2 T := by
    intro q hq r hr eq
    have h:=congrArg (fun k : ℕ => 2^k) eq
    rw [pure_eq hq,pure_eq hr] at h
    omega
  have pos : ∀ i ∈ T.image exp2, 0 < i := by
    intro i hi
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hi
    rcases odd q (sub hq) with ⟨k,hk⟩
    have hh:=pure_eq hq
    by_contra! non
    simp [show exp2 q=0 by omega] at hh
    omega
  have h:=triangular (T.image exp2) pos
  rw [card_image_of_injOn inj,sum_image inj] at h
  exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg sub (by intros;omega)))

theorem paid_count {c a u : ℕ} {S : Finset ℕ} (hc : 0<c) (hs : ∀ z ∈ S, z.Prime)
    (bal : u*(∏ z ∈ S, (1+z)) = (2*(2^a*c))*(∏ z ∈ S,z)) :
    3^(paidTips S).card ≤ c := by
  let T := paidTips S
  have sub : T ⊆ S := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have lf (q : ℕ) (hq : q ∈ T) (z : ℕ) (hz : z ∈ S) (dv : z ∣ 1+q) : False := by
    have emp:=card_eq_zero.mp (mem_filter.mp (mem_filter.mp hq).1).2
    have mem : z ∈ kids S q := mem_filter.mpr ⟨hz,by simpa [Nat.add_comm] using dv⟩
    simpa [emp] using mem
  have D:=Nat.le_of_dvd hc (payment hs bal sub lf)
  have each (q : ℕ) (hq : q ∈ T) : 3≤oddShift q := by
    have h := (mem_filter.mp hq).2
    have h0 := Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)
    change 1 ≤ oddShift q at h0
    have ne2 : oddShift q ≠ 2 := fun eq => Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0) (show 2 ∣ oddShift q by simp [eq])
    omega
  have cmp:=Finset.prod_le_prod' each
  simpa only [prod_const] using cmp.trans D

theorem two_budget {a c u : ℕ} {S : Finset ℕ} (hc : Odd c) (hs : ∀ q ∈ S, Odd q)
    (bal : u*(∏ z ∈ S, (1+z)) = (2*(2^a*c))*(∏ z ∈ S,z)) :
    (∑ q ∈ S,exp2 q) ≤ a+1 := by
  let e:=∑ q ∈ S,exp2 q
  have dvs : 2^e ∣ ∏ q ∈ S,(1+q) := by
    dsimp only [e]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun q _ => Nat.ordProj_dvd _ _)
  have dv := dvs.mul_left u
  rw [bal] at dv
  have co : Nat.Coprime 2 (c*(∏ q ∈ S,q)) :=
    hc.coprime_two_left.mul_right (Nat.Coprime.prod_right (fun q hq => (hs q hq).coprime_two_left))
  have whole : 2^e ∣ 2^(a+1)*(c*(∏ q ∈ S,q)) := by
    simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using dv
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp ((co.pow_left e).dvd_of_dvd_mul_right whole)
end FixedForks


namespace FixedForks
open Finset
-- Squarefree support lemma from the authors of upstream PR 42421.
lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime) :
    Squarefree (∏ s ∈ T, s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hT x (Finset.mem_insert_self x s)
    have hs : ∀ t ∈ s, t.Prime := fun t ht => hT t (Finset.mem_insert_of_mem ht)
    have hcop : Nat.Coprime x (∏ t ∈ s, t) :=
      Nat.coprime_prod_right_iff.mpr fun t ht =>
        hx.coprime_iff_not_dvd.mpr fun hd =>
          hxs (((hs t ht).dvd_iff_eq hx.ne_one).mp hd ▸ ht)
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

theorem summary {a c u : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hs : ∀ q ∈ S, q.Prime ∧ Odd q ∧ ¬q ∣ c)
    (bal : u*(∏ z ∈ S, (1+z)) = (2*(2^a*c))*(∏ z ∈ S,z)) :
    ∃ m b : ℕ, excess S + (S \ S.biUnion (kids S)).card = m+b ∧
      m*(m+1) ≤ 2*(a+1) ∧ 3^b ≤ c := by
  classical
  have un (x : ℕ) (hx : x ∈ S) (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ S)
      (xq : x ∣ q+1) (xr : x ∣ r+1) : q=r := by
    by_contra ne
    have e : r ∈ S.erase q := mem_erase.mpr ⟨Ne.symm ne,hr⟩
    have both : (1+q)*(1+r) ∣ ∏ z ∈ S,(1+z) := by
      rw [← mul_prod_erase S (fun z => 1+z) hq]
      exact Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ e)
    have xx : x*x ∣ (2*(2^a*c))*(∏ z ∈ S,z) := by
      rw [← bal]
      apply dvd_mul_of_dvd_right _ u
      apply Dvd.dvd.trans _ both
      simpa only [Nat.add_comm] using Nat.mul_dvd_mul xq xr
    have cop : x.Coprime (2*(2^a*c)) :=
      (hs x hx).2.1.coprime_two_right.mul_right
        ((hs x hx).2.1.coprime_two_right.pow_right _ |>.mul_right
          ((hs x hx).1.coprime_iff_not_dvd.mpr (hs x hx).2.2))
    exact (hs x hx).1.not_isUnit (squarefree_prod_primes (fun z hz => (hs z hz).1)
      _ ((cop.mul_left cop).dvd_of_dvd_mul_left xx))
  refine ⟨(pureTips S).card,(paidTips S).card,?_,?_,?_⟩
  · rw [forest_budget S un]
    exact ((tips S).card_filter_add_card_filter_not (fun q => oddShift q=1)).symm
  · exact (pure_tri (fun q hq => (hs q hq).2.1)).trans
      (Nat.mul_le_mul_left 2 (two_budget hc (fun q hq => (hs q hq).2.1) bal))
  · exact paid_count (Nat.pos_of_ne_zero (fun e => by simpa [e] using hc)) (fun q hq => (hs q hq).1) bal
end FixedForks

#print axioms FixedForks.summary
