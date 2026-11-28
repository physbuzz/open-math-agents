import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib
/-! The exponent class a ≡ 292 (mod 584) cannot occur at a sole repeated odd prime 3.
The key prime and 17 both occur in the binary seed, and its shift supplies 17 again. -/
namespace Binary292
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zmod_ne_one facts kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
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
set_option maxRecDepth 10000 in
theorem prime_witness : Nat.Prime 19602880710043505617 := by
  refine lucas_primality 19602880710043505617 (11 : ZMod 19602880710043505617) ?_ (fun q hq hd => ?_)
  · rw [show 19602880710043505617 - 1 = 19602880710043505616 by norm_num]
    reduce_mod_char
  · have fac : 19602880710043505617 - 1 = [2^4,3^3,7^1,73^1,2347^1,26717^1,1416167^1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (19602880710043505617-1)/2=9801440355021752808 by norm_num]
      have value : (11 : ZMod 19602880710043505617)^9801440355021752808 = ((19602880710043505616:ℕ):ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (19602880710043505617-1)/3=6534293570014501872 by norm_num]
      have value : (11 : ZMod 19602880710043505617)^6534293570014501872 = ((4941238039005650678:ℕ):ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (19602880710043505617-1)/7=2800411530006215088 by norm_num]
      have value : (11 : ZMod 19602880710043505617)^2800411530006215088 = ((18155219356987506185:ℕ):ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (19602880710043505617-1)/73=268532612466349392 by norm_num]
      have value : (11 : ZMod 19602880710043505617)^268532612466349392 = ((15787037513506703924:ℕ):ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2347)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (19602880710043505617-1)/2347=8352313894351728 by norm_num]
      have value : (11 : ZMod 19602880710043505617)^8352313894351728 = ((11069746094553276543:ℕ):ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 26717)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (19602880710043505617-1)/26717=733723124229648 by norm_num]
      have value : (11 : ZMod 19602880710043505617)^733723124229648 = ((15371605479806332038:ℕ):ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1416167)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (19602880710043505617-1)/1416167=13842209788848 by norm_num]
      have value : (11 : ZMod 19602880710043505617)^13842209788848 = ((3416496384498556845:ℕ):ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

theorem exclude {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3) :
    padicValNat 2 n % 584 ≠ 292 := by
  intro bad
  obtain ⟨d3,hs⟩:=simple_of_unique_repeated h.2.ne' rep
  have pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d3,h.2.ne'⟩
  obtain ⟨hp,E⟩:=kernel_balance_one h pf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨-,seed,-,unique,-⟩:=facts hp (prime_dvd_prime_pow (z:=3) (e:=n.factorization 3) (by decide)) E
  have base : 2^292+1 ∣ 2^(padicValNat 2 n)+1 := by
    simpa only [Nat.add_comm 1] using (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=292) bad)
  have dp := (show 19602880710043505617 ∣ 2^292+1 by decide +kernel).trans base
  have ds := (show 17 ∣ 2^292+1 by decide +kernel).trans base
  have pin := seed 19602880710043505617 prime_witness (by decide) (by decide) dp
  exact unique 17 (by decide) (by decide) (by decide) ds 19602880710043505617 pin (by decide +kernel)
end Binary292

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h rep _ _ _ _ residue _
  exact (Binary292.exclude h rep residue).elim
