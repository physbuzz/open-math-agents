import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Distinct 2 mod 3 prime divisors of the exponent of a repeated prime force distinct repeated source primes in the assigned Erdős 1052 branch. The source witness extraction refines @adammcarter’s parent reduction. Credit: @physbuzz. -/
namespace RepeatedSource

/-- Two distinct odd prime exponent layers have disjoint alternating quotients. -/
theorem layer_injective {q d f r Q F : ℕ} (hd : d.Prime) (hf : f.Prime)
    (od : Odd d) (of' : Odd f) (hr : r.Prime)
    (eqd : (q+1)*Q=1+q^d) (eqf : (q+1)*F=1+q^f)
    (md : Nat.ModEq (q+1) Q d) (mf : Nat.ModEq (q+1) F f)
    (rd : r ∣ Q) (rf : r ∣ F) : d=f := by
  by_contra ne
  let : Fact r.Prime := ⟨hr⟩
  let x : ZMod r := -(q : ZMod r)
  have powOne (t V : ℕ) (ot : Odd t) (e : (q+1)*V=1+q^t) (dv : r ∣ V) : x^t=1 := by
    have zero : ((1+q^t : ℕ) : ZMod r)=0 := (ZMod.natCast_eq_zero_iff ..).mpr
      (e ▸ dvd_mul_of_dvd_right dv (q+1))
    push_cast at zero
    change (-(q : ZMod r))^t=1
    rw [ot.neg_pow]
    linear_combination -zero
  have ordD:=orderOf_dvd_of_pow_eq_one (powOne d Q od eqd rd)
  have ordF:=orderOf_dvd_of_pow_eq_one (powOne f F of' eqf rf)
  have cop:=(Nat.coprime_primes hd hf).mpr ne
  have orderOne : orderOf x=1 := Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd ordD ordF)
  have base := pow_orderOf_eq_one x
  rw [orderOne,pow_one] at base
  change -(q : ZMod r)=1 at base
  have rq : r ∣ q+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast;linear_combination -base)
  have divides (t V : ℕ) (m : Nat.ModEq (q+1) V t) (v : r ∣ V) : r ∣ t := by
    exact Nat.dvd_of_mod_eq_zero (by rw [←m.of_dvd rq,Nat.mod_eq_zero_of_dvd v])
  have ed := (Nat.prime_dvd_prime_iff_eq hr hd).mp (divides d Q md rd)
  have ef := (Nat.prime_dvd_prime_iff_eq hr hf).mp (divides f F mf rf)
  exact ne (ed.symm.trans ef)


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self
  two_dvd_of_isUnitaryPerfect exists_quot_mod one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul
  dvd_two_mul_of_src le_fact_of_sq pmod_two_even pmod_two_odd pmod_one)


/- The witness extraction refines @adammcarter’s div_src, retaining its quotient. -/
theorem quotient_source {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (ha : padicValNat 2 n % 2 = 0)
    {q : ℕ} (hq : q ∈ n.primeFactors) (hq3 : q % 3 = 2) (hqo : n.factorization q % 2 = 1)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    {d : ℕ} (hd : d.Prime) (hdm : d ∣ n.factorization q) (hd3 : d % 3 = 2) :
    ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ ∃ Q, (q+1)*Q=1+q^d ∧ Nat.ModEq (q+1) Q d ∧ r ∣ Q := by
  have hn : n ≠ 0 := h.2.ne'
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq2 := q_ne_two ha hqo
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hqp.eq_two_or_odd'.resolve_left hq2)
  obtain ⟨k, hk⟩ := hdm
  have hkodd : k % 2 = 1 := by
    have : Odd (d * k) := hk ▸ Nat.odd_iff.mpr hqo
    exact Nat.odd_iff.mp (Nat.odd_mul.mp this).2
  have hdodd : d % 2 = 1 := by
    have : Odd (d * k) := hk ▸ Nat.odd_iff.mpr hqo
    exact Nat.odd_iff.mp (Nat.odd_mul.mp this).1
  have hmod : n.factorization q % (2 * d) = d := by
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    have hd1 := hd.two_le
    rw [hk, show d * (2 * j + 1) = d + 2 * d * j by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨Q, hQ, hQm⟩ := exists_quot_mod (z := q) (e := d) (Nat.odd_iff.mpr hdodd)
  have hQ3 : Q % 3 = 2 := by
    have := Nat.ModEq.of_dvd (by omega : 3 ∣ q + 1) hQm
    unfold Nat.ModEq at this
    omega
  have hQ2 : Q % 2 = 1 := by
    have := Nat.ModEq.of_dvd (by omega : 2 ∣ q + 1) hQm
    unfold Nat.ModEq at this
    omega
  obtain ⟨r, hr, hrQ, hr3⟩ := exists_prime_mod3 Q hQ3
  have hrd : r ∣ 1 + q ^ d := by
    rw [hQ]
    exact Dvd.dvd.mul_left hrQ _
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hrq : r ≠ q := by
    intro hrq
    have h1 : q ∣ q ^ d := dvd_pow_self q hd.ne_zero
    have h1' : q ∣ 1 + q ^ d := hrq ▸ hrd
    have : q ∣ 1 := (Nat.dvd_add_right h1).mp (by rw [add_comm]; exact h1')
    exact hqp.one_lt.ne' (Nat.dvd_one.mp this)
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hr hr2)
    (dvd_two_mul_of_src h hq (hrd.trans (one_add_pow_dvd_of_odd_mul hmod)))
  exact ⟨r, mem_S_of h hS huniq hr hr2 hr3 hrq hrn, hrq, hr3, Q, hQ.symm, hQm, hrQ⟩


/-- Distinct prime divisors of the repeated odd exponent that are 2 modulo 3
require distinct other repeated primes in the same residue class. -/
theorem distinct_sources {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (ha : padicValNat 2 n % 2=0)
    (hq : q ∈ n.primeFactors) (hq3 : q%3=2) (hqo : n.factorization q%2=1)
    (unique : ∀ t ∈ n.primeFactors, t%3=2 → n.factorization t%2=1 → t=q) :
    (((n.factorization q).primeFactors).filter (fun d => d%3=2)).card ≤
      ((S.erase q).filter (fun r => r%3=2)).card := by
  classical
  let D:=((n.factorization q).primeFactors).filter (fun d => d%3=2)
  let Z:=(S.erase q).filter (fun r => r%3=2)
  have get (d : D) : ∃ r : Z, ∃ Q, (q+1)*Q=1+q^d.val ∧
        Nat.ModEq (q+1) Q d.val ∧ r.val ∣ Q := by
    obtain ⟨m,dm⟩:=Finset.mem_filter.mp d.property
    obtain ⟨r,hr,rq,r3,Q,e,modulo,dv⟩:=quotient_source h hS ha hq hq3 hqo unique
      (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m) dm
    exact ⟨⟨r,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨rq,hr⟩,r3⟩⟩,Q,e,modulo,dv⟩
  choose f Q eq mo dv using get
  have pr (d : D) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp d.property).1
  have od (d : D) : Odd d.val := by
    have hdn:=Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp d.property).1
    obtain ⟨j,ej⟩:=hdn
    exact (Nat.odd_mul.mp (ej ▸ Nat.odd_iff.mpr hqo)).1
  have inj : Function.Injective f := by
    intro a b same
    have rS:=Finset.mem_of_mem_erase (Finset.mem_filter.mp (f a).property).1
    apply Subtype.ext
    exact layer_injective (pr a) (pr b) (od a) (od b) ((hS _).mp rS).1
      (eq a) (eq b) (mo a) (mo b) (dv a) (same.symm ▸ dv b)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

end RepeatedSource
#print axioms RepeatedSource.distinct_sources
