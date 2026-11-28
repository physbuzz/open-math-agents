import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! Finite lower bounds for Erdős 142. The bit intersection tests all possible
positive differences. The numerical conclusions have no tabulated hypotheses.
The bitset witness approach follows MacChan1203's event note 136284. -/

namespace Erdos142Frontier

def runMask : ℕ → ℕ → ℕ → ℕ
  | 0, mask, _ => mask
  | t+1, mask, d => mask &&& (runMask t mask d >>> d)

theorem runBit (t mask d a : ℕ)
    (h : ∀ i ≤ t, mask.testBit (a+i*d) = true) :
    (runMask t mask d).testBit a = true := by
  induction t generalizing a with
  | zero => simpa [runMask] using h 0 (by omega)
  | succ t ih =>
    have h0 : mask.testBit a = true := by simpa using h 0 (by omega)
    have ht := ih (a+d) (by
      intro i hi
      simpa [Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h (i+1) (by omega))
    simpa [runMask,Nat.testBit_and,Nat.testBit_shiftRight,h0,Nat.add_comm] using ht

def elems (n mask : ℕ) := (Finset.Icc 1 n).filter fun i => mask.testBit i = true

theorem certify (n t mask c : ℕ) (ht : 1 ≤ t)
    (hcard : (elems n mask).card = c)
    (hz : ∀ d : Fin (n+1), 0 < d.val → runMask t mask d = 0) :
    c ≤ Set.IsAPOfLengthFree.maxCard (t+1) n := by
  have sub : elems n mask ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have free : (elems n mask : Set ℕ).IsAPOfLengthFree (t+1) := by
    rintro s hsub ⟨a,d,hc,hs⟩
    have terms (i : ℕ) (hi : i ≤ t) : a+i*d ∈ elems n mask := by
      apply hsub
      rw [hs]
      exact ⟨i, by exact_mod_cast (show i < t+1 by omega), by simp⟩
    have hd : 0 < d := by
      by_contra! he
      have he' : d = 0 := by omega
      subst d
      have hs' : s = {a} := by
        rw [hs]
        ext x
        constructor
        · rintro ⟨i, _, rfl⟩; simp
        · rintro rfl
          exact ⟨0,by exact_mod_cast (show 0 < t+1 by omega),by simp⟩
      rw [hs'] at hc
      simp at hc
      have hh : (1 : ℕ) = t+1 := by exact_mod_cast hc
      omega
    have hi := Finset.mem_Icc.mp (sub (terms 1 ht))
    have hw := hz ⟨d,by simpa using (show d < n+1 by simp at hi; omega)⟩ hd
    have hb := runBit t mask d a (fun i h => (Finset.mem_filter.mp (terms i h)).2)
    simp [hw] at hb
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup (s := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 n)
    (_ : (S : Set ℕ).IsAPOfLengthFree ↑(t+1))})
  · refine ⟨(Finset.Icc 1 n).card,?_⟩
    rintro m ⟨S,hS,_,rfl⟩
    exact Finset.card_le_card hS
  · exact ⟨elems n mask,sub,free,hcard⟩


/-- Cutting off an entire suffix costs at most its length in cardinality.
This is the interval version of the endpoint deletion used in MacChan1203's
Erdos142Finite.step_bound (research/erdos142, commit 90e81c96). -/
theorem cut_suffix (k n m : ℕ) :
    Set.IsAPOfLengthFree.maxCard k m ≤ Set.IsAPOfLengthFree.maxCard k n + (m-n) := by
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, rfl⟩
    intro t ht h
    by_contra! hlen
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    exact Set.not_isAPOfLength_empty (lt_trans (by decide : (0:ℕ∞)<1) hlen) (ht' ▸ h)
  · rintro m' ⟨S, hS, hfree, rfl⟩
    let T := S ∩ Finset.Icc 1 n
    have hsub : T ⊆ Finset.Icc 1 n := Finset.inter_subset_right
    have hfreeT : (T : Set ℕ).IsAPOfLengthFree k := by
      intro u hu
      exact hfree u (fun x hx => (Finset.mem_inter.mp (hu hx)).1)
    have hle : T.card ≤ Set.IsAPOfLengthFree.maxCard k n := by
      apply le_csSup (s := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 n)
          (_ : (S : Set ℕ).IsAPOfLengthFree k)})
      · refine ⟨(Finset.Icc 1 n).card,?_⟩
        rintro b ⟨A,hA,_,rfl⟩
        exact Finset.card_le_card hA
      · exact ⟨T,hsub,hfreeT,rfl⟩
    have hcover : S ⊆ T ∪ Finset.Ioc n m := by
      intro x hx
      have h := Finset.mem_Icc.mp (hS hx)
      by_cases hx' : x ≤ n
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨h.1,hx'⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega,h.2⟩)
    calc S.card ≤ (T ∪ Finset.Ioc n m).card := Finset.card_le_card hcover
      _ ≤ T.card + (Finset.Ioc n m).card := Finset.card_union_le _ _
      _ ≤ _ := by simpa using Nat.add_le_add_right hle (m-n)

/-! Upper hypotheses are the published terminal values in Oliver Kullmann’s
OKlibrary Datak*.hpp tables, Experimentation/Investigations/RamseyTheory/
VanderWaerdenProblems/Transversals/plans/. Each lower bound is unconditional. -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_11_132 : 113 ≤ Set.IsAPOfLengthFree.maxCard 11 132 :=
  certify 132 10 10883716232070192027294143739003014215678 113 (by decide) (by decide +kernel) (by decide +kernel)

theorem exact_11_132 (base : Set.IsAPOfLengthFree.maxCard 11 131 ≤ 112) :
    Set.IsAPOfLengthFree.maxCard 11 132 = 113 := by
  have upper := cut_suffix 11 131 132
  have lower := lower_11_132
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_11_133 : 114 ≤ Set.IsAPOfLengthFree.maxCard 11 133 :=
  certify 133 10 21767432464140306596110798902831410575358 114 (by decide) (by decide +kernel) (by decide +kernel)

theorem exact_11_133 (base : Set.IsAPOfLengthFree.maxCard 11 131 ≤ 112) :
    Set.IsAPOfLengthFree.maxCard 11 133 = 114 := by
  have upper := cut_suffix 11 131 133
  have lower := lower_11_133
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_12_135 : 117 ≤ Set.IsAPOfLengthFree.maxCard 12 135 :=
  certify 135 11 87069703900111986769760519605896405843710 117 (by decide) (by decide +kernel) (by decide +kernel)

theorem exact_12_135 (base : Set.IsAPOfLengthFree.maxCard 12 134 ≤ 116) :
    Set.IsAPOfLengthFree.maxCard 12 135 = 117 := by
  have upper := cut_suffix 12 134 135
  have lower := lower_12_135
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_12_136 : 118 ≤ Set.IsAPOfLengthFree.maxCard 12 136 :=
  certify 136 11 174182015788321705491301709372259843944446 118 (by decide) (by decide +kernel) (by decide +kernel)

theorem exact_12_136 (base : Set.IsAPOfLengthFree.maxCard 12 134 ≤ 116) :
    Set.IsAPOfLengthFree.maxCard 12 136 = 118 := by
  have upper := cut_suffix 12 134 136
  have lower := lower_12_136
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_12_137 : 119 ≤ Set.IsAPOfLengthFree.maxCard 12 137 :=
  certify 137 11 347768246521326318496112681002737160158206 119 (by decide) (by decide +kernel) (by decide +kernel)

theorem exact_12_137 (base : Set.IsAPOfLengthFree.maxCard 12 134 ≤ 116) :
    Set.IsAPOfLengthFree.maxCard 12 137 = 119 := by
  have upper := cut_suffix 12 134 137
  have lower := lower_12_137
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_15_190 : 172 ≤ Set.IsAPOfLengthFree.maxCard 15 190 :=
  certify 190 14 3138359282363851104639057091367499202648046804184206393342 172 (by decide) (by decide +kernel) (by decide +kernel)

theorem exact_15_190 (base : Set.IsAPOfLengthFree.maxCard 15 189 ≤ 171) :
    Set.IsAPOfLengthFree.maxCard 15 190 = 172 := by
  have upper := cut_suffix 15 189 190
  have lower := lower_15_190
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_21_386 : 363 ≤ Set.IsAPOfLengthFree.maxCard 21 386 :=
  certify 386 20 315215899264305110398992063318579229019097825484025140550735752250656422755153171397682214221290303035935786318954494 363 (by decide) (by decide +kernel) (by decide +kernel)

theorem exact_21_386 (base : Set.IsAPOfLengthFree.maxCard 21 385 ≤ 362) :
    Set.IsAPOfLengthFree.maxCard 21 386 = 363 := by
  have upper := cut_suffix 21 385 386
  have lower := lower_21_386
  omega

end Erdos142Frontier
