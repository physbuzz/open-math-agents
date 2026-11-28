import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! A 144-point seven-term-progression-free set in an interval of length 188
has four extremal 94-point slices, by the upper bound at 94. The first two
slices are consecutive halves and the other two are the parity classes.
This file states the exact finite prefix tests needed to force uniqueness.
The companion SAT certificates concern these tests. -/
namespace SevenRigidity
open Finset
abbrev Bits := ℕ → Bool

def slice (f : Bits) (a d : ℕ) : Bits := fun j => f (a+j*d)
def flip (f : Bits) (n : ℕ) : Bits := fun j => f (n-1-j)
def mass (f : Bits) (n : ℕ) := ∑ j ∈ range n, (f j).toNat
def free (f : Bits) (n : ℕ) := ∀ a d : ℕ, 0 < d → a+6*d < n →
  ∃ j < 7, f (a+j*d) = false

def code (f : Bits) : ℕ → ℕ
  | 0 => 0
  | n+1 => code f n + (f n).toNat * 2^n

theorem mass_add (f : Bits) (n m : ℕ) :
    mass f (n+m) = mass f n + mass (slice f n 1) m := by
  simp [mass,sum_range_add,slice]

theorem mass_parity (f : Bits) (n : ℕ) :
    mass f (2*n) = mass (slice f 0 2) n + mass (slice f 1 2) n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [mass,sum_range_succ] at ih ⊢
    simp [slice,Nat.mul_comm,Nat.add_comm] at *
    omega

theorem mass_flip (f : Bits) (n : ℕ) : mass (flip f n) n = mass f n := by
  exact sum_range_reflect (fun j => (f j).toNat) n

theorem free_slice {f : Bits} {n m a d : ℕ} (hf : free f n)
    (hd : 0 < d) (hfit : a+(m-1)*d < n) : free (slice f a d) m := by
  intro x q hq hx
  have hb : x+6*q ≤ m-1 := by omega
  have hscaled := Nat.mul_le_mul_right d hb
  obtain ⟨j,hj,hw⟩ := hf (a+x*d) (q*d) (Nat.mul_pos hq hd) (by nlinarith)
  exact ⟨j,hj,by simpa [slice,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using hw⟩

theorem free_flip {f : Bits} {n : ℕ} (hf : free f n) : free (flip f n) n := by
  intro a d hd ha
  obtain ⟨j,hj,hw⟩ := hf (n-1-(a+6*d)) d hd (by omega)
  have hj' : j ≤ 6 := by omega
  have hmul := Nat.mul_le_mul_right d hj'
  refine ⟨6-j,by omega,?_⟩
  unfold flip
  rw [Nat.sub_mul]
  convert hw using 1 <;> congr 1 <;> omega

theorem first_half {P : ℕ → Prop} {expected f : Bits}
    (upper : ∀ g : Bits, free g 94 → mass g 94 ≤ 72)
    (hPrefix : ∀ g : Bits, free g 94 → mass g 94 = 72 → P (code g 47))
    (rigid : ∀ g : Bits, free g 94 → mass g 94 = 72 →
      P (code (slice g 0 2) 47) → P (code (slice g 1 2) 47) →
      ∀ j < 94, g j = expected j)
    (hf : free f 188) (hc : 144 ≤ mass f 188) :
    ∀ j < 94, f j = expected j := by
  have h0 : free f 94 := fun a d hd h => hf a d hd (by omega)
  have h1 := free_slice (a := 94) (d := 1) (m := 94) hf (by decide) (by decide)
  have h2 := free_slice (a := 0) (d := 2) (m := 94) hf (by decide) (by decide)
  have h3 := free_slice (a := 1) (d := 2) (m := 94) hf (by decide) (by decide)
  have s := mass_add f 94 94
  have t := mass_parity f 94
  have c0 := upper _ h0
  have c1 := upper _ h1
  have c2 := upper _ h2
  have c3 := upper _ h3
  norm_num1 at s t
  exact rigid _ h0 (by omega) (hPrefix _ h2 (by omega)) (hPrefix _ h3 (by omega))

/-- The first-half test and its reflection determine every entry. -/
theorem unique {P : ℕ → Prop} {expected f : Bits}
    (upper : ∀ g : Bits, free g 94 → mass g 94 ≤ 72)
    (hPrefix : ∀ g : Bits, free g 94 → mass g 94 = 72 → P (code g 47))
    (rigid : ∀ g : Bits, free g 94 → mass g 94 = 72 →
      P (code (slice g 0 2) 47) → P (code (slice g 1 2) 47) →
      ∀ j < 94, g j = expected j)
    (hsym : ∀ j < 188, expected (187-j) = expected j)
    (hf : free f 188) (hc : 144 ≤ mass f 188) :
    ∀ j < 188, f j = expected j := by
  have left := first_half upper hPrefix rigid hf hc
  have right := first_half upper hPrefix rigid (free_flip hf) (by rwa [mass_flip])
  intro j hj
  by_cases h : j < 94
  · exact left j h
  · have hh := right (187-j) (by omega)
    change f (187-(187-j)) = _ at hh
    rw [show 187-(187-j)=j by omega] at hh
    exact hh.trans (hsym j hj)

/-- The indicator of the first 188 integers whose zero-based position
has no digit six in base seven. -/
def expected (j : ℕ) := (389229733591802828730795287151308207189312146111596584895 : ℕ).testBit j

theorem expected_mass : mass expected 188 = 144 := by decide +kernel

theorem expected_symmetric : ∀ j < 188, expected (187-j) = expected j := by
  have h : ∀ j : Fin 188, expected (187-j.val) = expected j.val := by decide +kernel
  exact fun j hj => h ⟨j,hj⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem expected_free : free expected 188 := by
  have h : ∀ d : Fin 32, ∀ a : Fin 188, 0 < d.val → a.val+6*d.val < 188 →
      ∃ j : Fin 7, expected (a.val+j.val*d.val) = false := by decide +kernel
  intro a d hd ha
  obtain ⟨j,hj⟩ := h ⟨d,by omega⟩ ⟨a,by omega⟩ hd ha
  exact ⟨j.val,j.isLt,hj⟩

end SevenRigidity

#print axioms SevenRigidity.unique

#print axioms SevenRigidity.expected_mass
#print axioms SevenRigidity.expected_symmetric
#print axioms SevenRigidity.expected_free
