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



set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_4_144_59 : 59 ≤ Set.IsAPOfLengthFree.maxCard 4 144 :=
  certify 144 3 41383015175715765708200546827438286604209614 59 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_4_147_60 : 60 ≤ Set.IsAPOfLengthFree.maxCard 4 147 :=
  certify 147 3 322492719958601961677605408062017882161552242 60 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_4_149_61 : 61 ≤ Set.IsAPOfLengthFree.maxCard 4 149 :=
  certify 149 3 1324143260294726774382020264184432769844532022 61 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_4_153_62 : 62 ≤ Set.IsAPOfLengthFree.maxCard 4 153 :=
  certify 153 3 16341123881065307378688694373689492594673367386 62 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_5_118_69 : 69 ≤ Set.IsAPOfLengthFree.maxCard 5 118 :=
  certify 118 4 601549933349746041831363859291863774 69 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_5_120_70 : 70 ≤ Set.IsAPOfLengthFree.maxCard 5 120 :=
  certify 120 4 2530501633786170152883725610018438010 70 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_5_123_71 : 71 ≤ Set.IsAPOfLengthFree.maxCard 5 123 :=
  certify 123 4 19880532306208747802899304328286862302 71 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_5_124_72 : 72 ≤ Set.IsAPOfLengthFree.maxCard 5 124 :=
  certify 124 4 41163151517368577139567677543579321310 72 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_5_126_73 : 73 ≤ Set.IsAPOfLengthFree.maxCard 5 126 :=
  certify 126 4 126195803378636839645318383619577445342 73 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_5_129_74 : 74 ≤ Set.IsAPOfLengthFree.maxCard 5 129 :=
  certify 129 4 1316863676685068853406517210969997164014 74 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_5_132_75 : 75 ≤ Set.IsAPOfLengthFree.maxCard 5 132 :=
  certify 132 4 8803425999280699111206545760080526719966 75 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_6_150_96 : 96 ≤ Set.IsAPOfLengthFree.maxCard 6 150 :=
  certify 150 5 2670332511368934162036917896306106229683895790 96 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_6_152_97 : 97 ≤ Set.IsAPOfLengthFree.maxCard 6 152 :=
  certify 152 5 11233820387206947365550344309448969004949370814 97 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_6_153_98 : 98 ≤ Set.IsAPOfLengthFree.maxCard 6 153 :=
  certify 153 5 22467641109550857945579402746839442292335306702 98 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_6_157_99 : 99 ≤ Set.IsAPOfLengthFree.maxCard 6 157 :=
  certify 157 5 359482257752813727129270443949431076677364907234 99 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_6_158_100 : 100 ≤ Set.IsAPOfLengthFree.maxCard 6 158 :=
  certify 158 5 707284678289888830743316927349033592590456290254 100 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_6_160_101 : 101 ≤ Set.IsAPOfLengthFree.maxCard 6 160 :=
  certify 160 5 2541141859498648740108345498622192449046645241790 101 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem lower_6_162_102 : 102 ≤ Set.IsAPOfLengthFree.maxCard 6 162 :=
  certify 162 5 11314851408273762579507763891114284310479880601334 102 (by decide) (by decide +kernel) (by decide +kernel)

end Erdos142Frontier
