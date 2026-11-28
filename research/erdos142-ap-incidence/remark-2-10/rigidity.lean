import Mathlib
/-! Extremizers proposed in Maran–Reddy–Sharma–Tripathi, Remark 2.10.
Coordinates in [0,p(p−1)] differ by one from those in the paper. -/
namespace MixedRigidity
open Finset

def hits (p : ℕ) (H : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a+(p-1)*d ≤ (p-1)*p →
    ∃ i < p, a+i*d ∈ H

def fiber (p r : ℕ) : Finset ℕ :=
  (range (if r=0 then p else p-1)).image (fun j => j*p+r)

def proposed (p r t : ℕ) : Finset ℕ := insert (t*p) (fiber p r)

lemma mem_fiber {p r x : ℕ} (hp : 1 < p) (hr : r < p) (hx : x≤(p-1)*p) :
    x ∈ fiber p r ↔ x%p = r := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  · intro h
    refine mem_image.mpr ⟨x/p,mem_range.mpr ?_,?_⟩
    · have hq : x/p ≤ p-1 := by
        apply (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr
        rw [Nat.mul_comm (p-1) p] at hx
        omega
      split_ifs with hz
      · omega
      · have he := Nat.mod_add_div x p
        by_contra! hn
        have hh : x/p=p-1 := by omega
        rw [hh,Nat.mul_comm p (p-1)] at he
        omega
    · rw [Nat.mul_comm,←h,Nat.add_comm,Nat.mod_add_div]

lemma cover (p r t : ℕ) [Fact p.Prime] (hr : r < p) (ht : t < p) :
    hits p (proposed p r t) := by
  have hp := (Fact.out : p.Prime).one_lt
  intro a d hd hend
  have dle : d ≤ p := by
    apply Nat.le_of_mul_le_mul_left (by omega : (p-1)*d≤(p-1)*p) (by omega)
  by_cases he : d=p
  · subst d
    have ha : a=0 := by omega
    exact ⟨t,ht,by simp [ha,proposed]⟩
  have hdlt : d < p := by omega
  have hn : (d : ZMod p) ≠ 0 := by
    intro hz
    have := congrArg ZMod.val hz
    simp [ZMod.val_natCast_of_lt hdlt] at this
    omega
  let z : ZMod p := ((r : ZMod p)-a)/d
  have hz : (a : ZMod p)+z*d=r := by dsimp [z];field_simp;ring
  have hcon : (a+z.val*d)%p = r := by
    have hc : ((a+z.val*d : ℕ) : ZMod p) = (r : ZMod p) := by
      push_cast
      rwa [ZMod.natCast_zmod_val]
    simpa [Nat.mod_eq_of_lt hr] using (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
  have hi := ZMod.val_lt z
  have hb := Nat.mul_le_mul_right d (show z.val ≤ p-1 by omega)
  exact ⟨z.val,hi,mem_insert_of_mem ((mem_fiber hp hr (by omega)).mpr hcon)⟩

theorem proposed_card {p r t : ℕ} (hp : 1 < p) (hr : r < p) (ht : t < p) :
    (proposed p r t).card=p := by
  have inj : Function.Injective (fun j : ℕ => j*p+r) := by
    intro i j hj
    change i*p+r=j*p+r at hj
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by omega)
  have h := card_image_of_injective (range (if r=0 then p else p-1)) inj
  have hc : (fiber p r).card = if r=0 then p else p-1 := by simpa [fiber] using h
  have hb := Nat.mul_le_mul_right p (show t ≤ p-1 by omega)
  have eq := mem_fiber hp hr hb
  simp only [Nat.mul_mod_left] at eq
  by_cases hz : r=0
  · rw [proposed,insert_eq_of_mem (eq.mpr hz.symm),hc,if_pos hz]
  · rw [proposed,card_insert_of_notMem (fun h => hz (eq.mp h).symm),hc,if_neg hz]
    omega
/-- A small covering set is one of the proposed sets exactly when it contains a whole residue class. -/
theorem classify_of_fiber {p : ℕ} (hp : 1 < p) {H : Finset ℕ}
    (hH : hits p H) (hcard : H.card ≤ p) {r : ℕ} (hr : r < p) (hsub : fiber p r ⊆ H) :
    ∃ t < p, H=proposed p r t := by
  obtain ⟨t,ht,hm⟩ := hH 0 p (by omega) (by simp)
  simp only [zero_add] at hm
  have hle : proposed p r t ⊆ H := insert_subset hm hsub
  exact ⟨t,ht,(eq_of_subset_of_card_le hle (by rwa [proposed_card hp hr ht])).symm⟩

private lemma mem_label {p r t : ℕ} (hp : 1 < p) (hr : r < p) : r ∈ proposed p r t := by
  have hq := Nat.mul_le_mul_right p (show 1 ≤ p-1 by omega)
  simp only [one_mul] at hq
  exact mem_insert_of_mem ((mem_fiber hp hr (by omega)).mpr (Nat.mod_eq_of_lt hr))

private lemma recover_label {p r s t u : ℕ} (hp : 1 < p) (hr : r < p) (hs : s < p)
    (hrpos : 0 < r) (h : proposed p r t = proposed p s u) : r=s := by
  have hm := mem_label (t:=t) hp hr
  rw [h] at hm
  rcases mem_insert.mp hm with he|hf
  · have hzero : r%p=0 := by rw [he];simp
    rw [Nat.mod_eq_of_lt hr] at hzero
    omega
  · have hb := Nat.mul_le_mul_right p (show 1 ≤ p-1 by omega)
    simp only [one_mul] at hb
    simpa [Nat.mod_eq_of_lt hr] using (mem_fiber hp hs (by omega : r≤(p-1)*p)).mp hf

private lemma recover_extra {p r t u : ℕ} (hp : 1 < p) (hr : r < p) (hn : r≠0)
    (ht : t < p) (h : proposed p r t = proposed p r u) : t=u := by
  have hm : t*p ∈ proposed p r t := mem_insert_self ..
  rw [h] at hm
  rcases mem_insert.mp hm with he|hf
  · exact Nat.eq_of_mul_eq_mul_right (by omega) he
  · have hb := Nat.mul_le_mul_right p (show t ≤ p-1 by omega)
    have := (mem_fiber hp hr hb).mp hf
    simp at this
    omega

def family (p : ℕ) (i : Option (Fin (p-1) × Fin p)) : Finset ℕ :=
  match i with
  | none => proposed p 0 0
  | some (r,t) => proposed p (r.val+1) t.val

theorem family_injective {p : ℕ} (hp : 1 < p) : Function.Injective (family p) := by
  rintro (_|⟨r,t⟩) (_|⟨s,u⟩) h
  · rfl
  · have hs:=s.isLt
    have he := recover_label hp (by omega : s.val+1 < p) (by omega) (by omega) h.symm
    omega
  · have hr:=r.isLt
    have he := recover_label hp (by omega : r.val+1 < p) (by omega) (by omega) h
    omega
  · have hr:=r.isLt
    have hs:=s.isLt
    have he := recover_label hp (by omega : r.val+1 < p) (by omega : s.val+1 < p) (by omega) h
    have hrs : r=s := Fin.ext (by omega)
    subst s
    have htu := recover_extra hp (by omega : r.val+1 < p) (by omega) t.isLt h
    have : t=u := Fin.ext htu
    subst u
    rfl

theorem family_card {p : ℕ} (hp : 1 < p) :
    (univ.image (family p)).card = (p-1)*p+1 := by
  rw [card_image_of_injective _ (family_injective hp)]
  simp

/-- Number of holes strictly before position n. -/
def pref (H : Finset ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, if i ∈ H then 1 else 0

lemma pref_le_size (H : Finset ℕ) (n : ℕ) : pref H n ≤ H.card := by
  classical
  simp only [pref,sum_boole]
  exact card_le_card (by intro x hx;exact (mem_filter.mp hx).2)

lemma pref_succ (H : Finset ℕ) (n : ℕ) :
    pref H (n+1) = pref H n + (if n ∈ H then 1 else 0) := by
  simp only [pref,sum_range_succ]

/-- Only step-one progressions enter this rigidity argument. -/
lemma block_gain {p : ℕ} {H : Finset ℕ} (hf : hits p H) (_hp : 0 < p)
    {a : ℕ} (ha : a+(p-1) ≤ (p-1)*p) : pref H a+1 ≤ pref H (a+p) := by
  obtain ⟨j,hj,hm⟩ := hf a 1 (by decide) (by simpa using ha)
  simp only [Nat.mul_one] at hm
  unfold pref
  rw [sum_range_add]
  have one : 1 ≤ ∑ i ∈ range p, if a+i ∈ H then 1 else 0 := by
    have h := single_le_sum (f:=fun i => if a+i ∈ H then (1:ℕ) else 0)
      (fun i _ => Nat.zero_le _) (mem_range.mpr hj)
    simpa [hm] using h
  omega

lemma many_blocks {p : ℕ} {H : Finset ℕ} (hf : hits p H) (hp : 0 < p)
    (a q : ℕ) (hfit : a+q*p≤(p-1)*p+1) :
    pref H a+q ≤ pref H (a+q*p) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul] at hfit ⊢
    have prev:=ih (by omega)
    have next:=block_gain hf hp (a:=a+q*p) (by omega)
    rw [Nat.add_assoc] at next
    omega

/-- In every covering by at most p holes, the covered multiples of p are
an interval of multiples. Primality is unnecessary. -/
theorem contiguous_multiples {p : ℕ} (hp : 1 < p) {H : Finset ℕ} (hf : hits p H)
    (hcount : H.card ≤ p) {t m u : ℕ} (htm : t ≤ m) (hmu : m ≤ u) (hu : u < p)
    (ht : t*p ∈ H) (hend : u*p ∈ H) : m*p ∈ H := by
  have span : ∀ i ≤ p-1, i*p≤(p-1)*p := fun i hi => Nat.mul_le_mul_right _ hi
  have st:=span t (by omega)
  have sm:=span m (by omega)
  have su:=span u (by omega)
  have addsub {i j : ℕ} (hij : i ≤ j) : i*p+(j-i)*p = j*p := by
    rw [←Nat.add_mul, Nat.add_sub_of_le hij]
  have first := many_blocks hf (by omega) 0 t (by omega)
  simp only [zero_add, pref, range_zero, sum_empty] at first
  change t ≤ pref H (t*p) at first
  have tm:=addsub htm
  have mu:=addsub hmu
  have ue:=addsub (show u ≤ p-1 by omega)
  have left := many_blocks hf (by omega) (t*p+1) (m-t) (by omega)
  have mid := many_blocks hf (by omega) (m*p) (u-m) (by omega)
  have right := many_blocks hf (by omega) (u*p+1) (p-1-u) (by omega)
  rw [show t*p+1+(m-t)*p=m*p+1 by omega] at left
  rw [mu] at mid
  rw [show u*p+1+(p-1-u)*p=(p-1)*p+1 by omega] at right
  rw [pref_succ,if_pos ht] at left
  rw [pref_succ,if_pos hend] at right
  have total := (pref_le_size H ((p-1)*p+1)).trans hcount
  by_contra hn
  rw [pref_succ,if_neg hn] at left
  omega

lemma pref_mono (H : Finset ℕ) : Monotone (pref H) := by
  intro a b hab
  unfold pref
  exact sum_le_sum_of_subset_of_nonneg (range_mono hab) (by intros;omega)

lemma aligned_prefix {p : ℕ} (hp : 1 < p) {H : Finset ℕ} (hf : hits p H)
    (hc : H.card ≤ p) {i u : ℕ} (hi : i ≤ u) (hu : u < p) (hh : u*p ∈ H) :
    pref H (i*p)=i := by
  have addsub {v w : ℕ} (h : v ≤ w) : v*p+(w-v)*p=w*p := by
    rw [←Nat.add_mul,Nat.add_sub_of_le h]
  have su := Nat.mul_le_mul_right p (show u ≤ p-1 by omega)
  have si := Nat.mul_le_mul_right p hi
  have iu:=addsub hi
  have ue:=addsub (show u ≤ p-1 by omega)
  have lo:=many_blocks hf (by omega) 0 i (by omega)
  have mid:=many_blocks hf (by omega) (i*p) (u-i) (by omega)
  have last:=many_blocks hf (by omega) (u*p+1) (p-1-u) (by omega)
  rw [iu] at mid
  rw [show u*p+1+(p-1-u)*p=(p-1)*p+1 by omega,pref_succ,if_pos hh] at last
  have total := (pref_le_size H ((p-1)*p+1)).trans hc
  simp only [zero_add] at lo
  omega

lemma same_block {p : ℕ} (hp : 1 < p) {H : Finset ℕ} (hf : hits p H)
    (hc : H.card ≤ p) {i u : ℕ} (hi : i < u) (hu : u < p) (hh : u*p ∈ H)
    {x y : ℕ} (hx : x ∈ H) (hy : y ∈ H) (hxl : i*p ≤ x) (hxu : x<(i+1)*p)
    (hyl : i*p ≤ y) (hyu : y<(i+1)*p) : x=y := by
  have l:=aligned_prefix hp hf hc (show i ≤ u by omega) hu hh
  have r:=aligned_prefix hp hf hc (show i+1 ≤ u by omega) hu hh
  have hx' := pref_succ H x
  have hy' := pref_succ H y
  rw [if_pos hx] at hx'
  rw [if_pos hy] at hy'
  have xlo := pref_mono H hxl
  have ylo := pref_mono H hyl
  have xhi := pref_mono H (show x+1≤(i+1)*p by omega)
  have yhi := pref_mono H (show y+1≤(i+1)*p by omega)
  rcases lt_trichotomy x y with h|h|h
  · have := pref_mono H (show x+1 ≤ y by omega)
    omega
  · exact h
  · have := pref_mono H (show y+1 ≤ x by omega)
    omega

/-- If a missing multiple of p is followed by q covered multiples, every
number from 1 through q divides the same integer strictly between 0 and p. -/
theorem boundary_divisors {p : ℕ} (hp : p.Prime) {H : Finset ℕ} (hf : hits p H)
    (hc : H.card ≤ p) {m q : ℕ} (hq : 0 < q) (hu : m+q < p)
    (hmiss : m*p ∉ H) (hrun : ∀ i, m < i → i ≤ m+q → i*p ∈ H) :
    ∃ r, 0 < r ∧ r < p ∧ ∀ d, 0 < d → d ≤ q → d ∣ r := by
  have hlast := hrun (m+q) (by omega) le_rfl
  have limit := Nat.mul_le_mul_right p (show m+q ≤ p-1 by omega)
  have end1 := Nat.mul_le_mul_right p (show m+1 ≤ m+q by omega)
  rw [Nat.succ_mul] at end1
  obtain ⟨r,hr,hw⟩:=hf (m*p) 1 (by decide) (by simpa using (show m*p+(p-1)≤(p-1)*p by omega))
  simp only [Nat.mul_one] at hw
  have hrpos : 0 < r := by
    by_contra! hn
    have : r=0 := by omega
    simp_all
  refine ⟨r,hrpos,hr,?_⟩
  intro d hd hdq
  have hdp : d < p := by omega
  have hdprod := Nat.mul_le_mul_right p hdq
  have short : (p-1)*d < p*d := Nat.mul_lt_mul_of_pos_right (by omega : p-1 < p) hd
  rw [Nat.mul_comm p d] at short
  have endq : m*p+(p-1)*d < (m+q)*p := by rw [Nat.add_mul];omega
  obtain ⟨j,hj,hx⟩:=hf (m*p) d hd (by omega)
  let x := m*p+j*d
  have jle:=Nat.mul_le_mul_right d (show j ≤ p-1 by omega)
  have xlt : x<(m+q)*p := by dsimp [x];omega
  have xlo : m*p ≤ x := by dsimp [x];omega
  let i := x/p
  have ipos : 0 < p := hp.pos
  have ixlo : i*p ≤ x := Nat.div_mul_le_self x p
  have ixhi : x<(i+1)*p := (Nat.div_lt_iff_lt_mul ipos).mp (Nat.lt_succ_self i)
  have mi : m ≤ i := (Nat.le_div_iff_mul_le ipos).mpr xlo
  have iu : i < m+q := (Nat.div_lt_iff_lt_mul ipos).mpr xlt
  by_cases same : i=m
  · have eq := same_block hp.one_lt hf hc (show m < m+q by omega) hu hlast hw hx
          (by omega) (by rw [Nat.succ_mul];omega) xlo (by change x < (m+1)*p; rwa [←same])
    change m*p+r=m*p+j*d at eq
    exact ⟨j,by rw [Nat.mul_comm];omega⟩
  · have hbase := hrun i (by omega) (by omega)
    have he := same_block hp.one_lt hf hc iu hu hlast hbase hx le_rfl
      (by rw [Nat.succ_mul];omega) ixlo ixhi
    have hdvd : p ∣ j*d := (Nat.dvd_add_right (show p ∣ m*p from dvd_mul_left ..)).mp
      (show p ∣ m*p+j*d from he ▸ dvd_mul_left ..)
    rcases hp.dvd_mul.mp hdvd with hdj|hdd
    · have hjz : j=0 := Nat.eq_zero_of_dvd_of_lt hdj hj
      simp [hjz,hmiss] at hx
    · exact False.elim ((Nat.not_dvd_of_pos_of_lt hd hdp) hdd)

theorem in_interval {p r t : ℕ} (hp : 1 < p) (hr : r < p) (ht : t < p) :
    proposed p r t ⊆ range ((p-1)*p+1) := by
  intro x hx
  apply mem_range.mpr
  rcases mem_insert.mp hx with h|h
  · have hb:=Nat.mul_le_mul_right p (show t ≤ p-1 by omega)
    omega
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hbound:=mem_range.mp hj
    by_cases hz : r=0
    · rw [if_pos hz] at hbound
      have hb:=Nat.mul_le_mul_right p (show j ≤ p-1 by omega)
      omega
    · rw [if_neg hz] at hbound
      have hb:=Nat.mul_le_mul_right p (show j+1 ≤ p-1 by omega)
      rw [Nat.succ_mul] at hb
      omega

theorem classification {p : ℕ} (hp : 1 < p) {H : Finset ℕ} (hf : hits p H)
    (hc : H.card ≤ p) (hfull : ∃ r < p, fiber p r ⊆ H) :
    H ∈ univ.image (family p) := by
  obtain ⟨r,hr,hs⟩ := hfull
  obtain ⟨t,ht,rfl⟩ := classify_of_fiber hp hf hc hr hs
  apply mem_image.mpr
  by_cases hz : r=0
  · subst r
    refine ⟨none,mem_univ _,?_⟩
    change insert _ _ = insert _ _
    have hb:=Nat.mul_le_mul_right p (show t ≤ p-1 by omega)
    have h₁ : t*p ∈ fiber p 0 := (mem_fiber hp (by omega) hb).mpr (by simp)
    have h₀ : 0*p ∈ fiber p 0 :=
      (mem_fiber hp (by omega) (by simp : 0*p≤(p-1)*p)).mpr (by simp)
    rw [insert_eq_of_mem h₀,insert_eq_of_mem h₁]
  · let r' : Fin (p-1) := ⟨r-1,by omega⟩
    let t' : Fin p := ⟨t,ht⟩
    refine ⟨some (r',t'),mem_univ _,?_⟩
    change proposed p (r-1+1) t = _
    rw [show r-1+1=r by omega]

theorem boundary_lcm {p : ℕ} (hp : p.Prime) {H : Finset ℕ} (hf : hits p H)
    (hc : H.card ≤ p) {m q : ℕ} (hq : 0 < q) (hu : m+q < p)
    (hmiss : m*p ∉ H) (hrun : ∀ i, m < i → i ≤ m+q → i*p ∈ H) :
    Nat.lcmUpto q < p := by
  obtain ⟨r,hr,hrp,all⟩ := boundary_divisors hp hf hc hq hu hmiss hrun
  have dvd : Nat.lcmUpto q ∣ r := by
    apply Finset.lcm_dvd
    intro d hd
    exact all d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  exact (Nat.le_of_dvd hr dvd).trans_lt hrp

/-- A proper run next to a missing multiple contains O(log p) multiples. -/
theorem boundary_exponential {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {H : Finset ℕ} (hf : hits p H) (hc : H.card ≤ p) {m q : ℕ} (hq : 0 < q)
    (hu : m+q < p) (hmiss : m*p ∉ H) (hrun : ∀ i, m < i → i ≤ m+q → i*p ∈ H) :
    2^(q/2) < p := by
  have h := boundary_lcm hp hf hc hq hu hmiss hrun
  have low := Chebyshev.two_pow_le_mul_lcmUpto q
  have lin : ∀ n : ℕ, 3 ≤ n → 2*n+2 ≤ 2^n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];omega
  by_cases hq6 : q < 6
  · interval_cases q <;> norm_num <;> omega
  have hh := lin (q/2) (by omega)
  have a : q+1 ≤ 2^(q/2) := by omega
  have sqle : 2^(q/2)*2^(q/2) ≤ 2^q := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! hbad
  have upper := Nat.mul_le_mul a hbad
  have strict := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < q+1)
  omega

/-- In an arbitrary residue column, a proper run can use only two other
holes to intercept the progressions from its adjacent missing point. -/
theorem boundary_two_offsets {p : ℕ} (hp : p.Prime) {H : Finset ℕ}
    (hf : hits p H) (hc : H.card ≤ p) {a q : ℕ} (_hq : 0 < q)
    (hfit : a+q*p ≤ (p-1)*p) (hmiss : a ∉ H)
    (hrun : ∀ i, 0 < i → i ≤ q → a+i*p ∈ H) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ (∀ e ∈ E, 0 < e ∧ e ≤ q*p) ∧
       ∀ d, 0 < d → d ≤ q → ∃ e ∈ E, d ∣ e := by
  classical
  have pos:=hp.pos
  have two:=hp.one_lt
  let t := a/p
  have ta : t*p ≤ a := Nat.div_mul_le_self ..
  have atp : a < (t+1)*p := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self t)
  have tq : t+q ≤ p-1 := Nat.le_of_mul_le_mul_left
    (show p*(t+q) ≤ p*(p-1) by
      rw [Nat.mul_comm p (t+q),Nat.add_mul,Nat.mul_comm p (p-1)];omega) pos
  let v := p-2-(t+q)
  have before:=many_blocks hf pos 0 t (by omega)
  simp only [zero_add] at before
  have premono:=pref_mono H ta
  have rightfit : a+q*p+1+v*p ≤ (p-1)*p+1 := by
    by_cases z : t+q=p-1
    · have : v=0 := by dsimp [v];omega
      simp [this,hfit]
    · have hv : t+1+q+v=p-1 := by dsimp [v];omega
      have he := congrArg (·*p) hv
      simp only [Nat.add_mul,Nat.one_mul] at he
      rw [Nat.succ_mul] at atp
      omega
  have after:=many_blocks hf pos (a+q*p+1) v rightfit
  have total:=(pref_le_size H (a+q*p+1+v*p)).trans hc
  let W := (range (q*p+1)).filter (fun i => a+i ∈ H)
  have win : pref H a+W.card=pref H (a+q*p+1) := by
    unfold pref
    rw [Nat.add_assoc,sum_range_add]
    simp [W]
  let P := (range q).image (fun i => (i+1)*p)
  have inj : Function.Injective (fun i : ℕ => (i+1)*p) := by
    intro i j h
    have e:=Nat.eq_of_mul_eq_mul_right pos h
    omega
  have pcs : P.card=q := by simp [P,card_image_of_injective _ inj]
  have sub : P⊆W := by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have hh:=mem_range.mp hi
    have ok:=Nat.mul_le_mul_right p (show i+1 ≤ q by omega)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hrun _ (by omega) (by omega)⟩
  let E:=W \ P
  have ec : E.card ≤ 2 := by
    have he : E.card = W.card-P.card := card_sdiff_of_subset sub
    have bound : t+W.card+v ≤ p := by omega
    have len : p ≤ 2+t+q+v := by dsimp [v];omega
    omega
  refine ⟨E,ec,?_,?_⟩
  · intro e he
    obtain ⟨hw,_⟩:=mem_sdiff.mp he
    obtain ⟨hlo,hh⟩:=mem_filter.mp hw
    have le:=mem_range.mp hlo
    have ne : e≠0 := by rintro rfl;simp_all
    omega
  · intro d hd hdq
    have dlt : d < p := ((hdq.trans (Nat.le_add_left q t)).trans tq).trans_lt (Nat.sub_lt pos (by decide))
    have comp:=Nat.mul_le_mul_right p hdq
    have strict:=Nat.mul_lt_mul_of_pos_right (by omega : p-1 < p) hd
    rw [Nat.mul_comm p d] at strict
    obtain ⟨j,hj,hh⟩:=hf a d hd (by omega)
    have jle:=Nat.mul_le_mul_right d (show j ≤ p-1 by omega)
    have existsW : j*d ∈ W := mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩
    refine ⟨j*d,mem_sdiff.mpr ⟨existsW,?_⟩,dvd_mul_left ..⟩
    intro hm
    obtain ⟨i,_,he⟩:=mem_image.mp hm
    have hdvd : p ∣ j*d := he ▸ dvd_mul_left ..
    rcases hp.dvd_mul.mp hdvd with h|h
    · have hjz:=Nat.eq_zero_of_dvd_of_lt h hj
      simp [hjz,hmiss] at hh
    · exact (Nat.not_dvd_of_pos_of_lt hd dlt) h

theorem column_lcm_bound {p : ℕ} (hp : p.Prime) {H : Finset ℕ}
    (hf : hits p H) (hc : H.card ≤ p) {a q : ℕ} (hq : 0 < q)
    (hfit : a+q*p ≤ (p-1)*p) (hmiss : a ∉ H)
    (hrun : ∀ i, 0 < i → i ≤ q → a+i*p ∈ H) :
    Nat.lcmUpto q ≤ (q*p)^2 := by
  obtain ⟨E,ec,rangeE,meets⟩:=boundary_two_offsets hp hf hc hq hfit hmiss hrun
  have hpos : 0 < E.prod id := prod_pos (fun i hi => (rangeE i hi).1)
  have hdvd : Nat.lcmUpto q ∣ E.prod id := by
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨e,he,de⟩:=meets d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    exact de.trans (dvd_prod_of_mem id he)
  calc
    Nat.lcmUpto q ≤ E.prod id := Nat.le_of_dvd hpos hdvd
    _ ≤ ∏ _ ∈ E, q*p := prod_le_prod' (fun i hi => (rangeE i hi).2)
    _ = (q*p)^E.card := by simp
    _ ≤ (q*p)^2 := Nat.pow_le_pow_right (Nat.mul_pos hq hp.pos) ec

def isRun (I : Finset ℕ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ i, a  ≤  i → i  ≤  b → i ∈ I

def column (H : Finset ℕ) (p r : ℕ) : Finset ℕ :=
  (range p).filter (fun i => r+i*p  ≤  (p-1)*p ∧ r+i*p ∈ H)

lemma column_advance {p : ℕ} (hp : 0 < p) {H : Finset ℕ} (hf : hits p H)
    (b i j : ℕ) (ij : i  ≤  j) (fit : b+j*p  ≤  (p-1)*p+1) :
    pref H (b+i*p)+(j-i)  ≤  pref H (b+j*p) := by
  have eq : b+i*p+(j-i)*p=b+j*p := by rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le ij]
  simpa only [eq] using many_blocks hf hp (b+i*p) (j-i) (by omega)

theorem two_column_runs {p : ℕ} (hp : 1 < p) {H : Finset ℕ} (hf : hits p H)
    (hc : H.card  ≤  p) {r : ℕ} (hr : r < p) :
    ∃ I J : Finset ℕ, column H p r = I∪J ∧ Disjoint I J ∧ isRun I ∧ isRun J := by
  let S:=column H p r
  let F:=fun i => pref H (r+i*p)
  let G:=fun i => pref H (r+i*p+1)
  let level:=fun h => S.filter (fun i => G i=i+h)
  have incF {i j : ℕ} (hi : i  ≤  j) (hj : r+j*p ≤ (p-1)*p) :
      F i+(j-i)  ≤  F j := column_advance (by omega) hf r i j hi (by omega)
  have incG {i j : ℕ} (hi : i  ≤  j) (hj : r+j*p ≤ (p-1)*p) :
      G i+(j-i)  ≤  G j := by
    simpa only [G,show ∀ i, r+1+i*p=r+i*p+1 by intro i;omega] using
      column_advance (by omega) hf (r+1) i j hi (by omega)
  have diff (i : ℕ) : G i = F i + (if r+i*p ∈ H then 1 else 0) := pref_succ ..
  have contains {i : ℕ} (hi : i ∈ S) :
      i < p ∧ r+i*p ≤ (p-1)*p ∧ r+i*p ∈ H := by
    obtain ⟨a,b⟩:=mem_filter.mp hi
    exact ⟨mem_range.mp a,b⟩
  have lo {i : ℕ} (fit : r+i*p ≤ (p-1)*p) : i  ≤  F i := by
    have h:=many_blocks hf (by omega) r i (by omega)
    change i  ≤  pref H (r+i*p)
    omega
  have upper (i : ℕ) : G i  ≤  i+2 := by
    by_cases large : p  ≤  i+2
    · exact ((pref_le_size ..).trans hc).trans large
    let q:=p-2-i
    have z : i+q=p-2 := by dsimp [q];omega
    have mulEq:=congrArg (·*p) z
    simp only [Nat.add_mul] at mulEq
    have endEq : (p-2)*p+p=(p-1)*p := by
      rw [←Nat.succ_mul,show (p-2).succ=p-1 by omega]
    have h:=many_blocks hf (by omega) (r+i*p+1) q (by omega)
    have tot:=(pref_le_size H (r+i*p+1+q*p)).trans hc
    change pref H (r+i*p+1) ≤ i+2
    omega
  have runs (h : ℕ) : isRun (level h) := by
    intro a ha b hb i hai hib
    obtain ⟨ha,hea⟩ := mem_filter.mp ha
    obtain ⟨hb,heb⟩ := mem_filter.mp hb
    have info:=contains hb
    have lim:=Nat.mul_le_mul_right p hib
    have fit : r+i*p ≤ (p-1)*p := by omega
    have left:=incG hai fit
    have right:=incG hib info.2.1
    have lower:=incF hib info.2.1
    have db:=diff b
    rw [if_pos info.2.2] at db
    change G a=a+h at hea
    change G b=b+h at heb
    have eq : G i=i+h := by omega
    have di:=diff i
    have hi : r+i*p ∈ H := by by_contra hn;rw [if_neg hn] at di;omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),fit,hi⟩,eq⟩
  refine ⟨level 1,level 2,?_,?_,runs 1,runs 2⟩
  · ext i
    constructor
    · intro hi
      have info:=contains hi
      have d:=diff i
      rw [if_pos info.2.2] at d
      have l:=lo info.2.1
      have u:=upper i
      by_cases eq : G i=i+1
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,eq⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,by omega⟩)
    · intro h
      rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).1
  · apply disjoint_left.mpr
    intro i ha hb
    have h1 : G i=i+1 := (mem_filter.mp ha).2
    have h2 : G i=i+2 := (mem_filter.mp hb).2
    omega


/-- Differences of function values are divisible by differences of arguments. -/
def preserves (N : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ i j, i  ≤  j → j  ≤  N → ((j:ℤ)-i)  ∣  f j-f i

lemma consecutive_zero {m z : ℤ} (h : m ∣ z) (h' : m-1 ∣ z) (bound : |z| < m*(m-1)) : z=0 :=
  Int.eq_zero_of_abs_lt_dvd ((show IsCoprime m (m-1) from ⟨1,-1,by ring⟩).mul_dvd h h') bound

/-- Every bounded monotone function on at least half this length that preserves
all congruences is affine. The constants suffice at the first prime after 53. -/
theorem affine_long {p N : ℕ} (hp : 59 ≤ p) (hN : p ≤ 2*N+3) (f : ℕ → ℤ)
    (f0 : f 0=0) (bounded : ∀ i ≤ N, 0 ≤ f i ∧ f i < (p:ℤ))
    (mono : ∀ i j, i ≤ j → j ≤ N → f i ≤ f j) (divs : preserves N f) :
    ∃ b : ℤ, 0 ≤ b ∧ b ≤ 4 ∧ ∀ i ≤ N, f i=b*i := by
  obtain ⟨a,ha,maximal⟩:=exists_max_image (range (N+1)) (fun i => f i-4*(i:ℤ))
    (show (range (N+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
  have an:=mem_range.mp ha
  have first:=maximal 0 (mem_range.mpr (by omega))
  simp only [Nat.cast_zero,mul_zero,sub_zero,f0] at first
  have fa:=bounded a (by omega)
  have az : 4*(a:ℤ)  <  p := by omega
  have aN : a+14 ≤ N := by omega
  let b:=f (a+1)-f a
  have endpt (j : ℕ) (hj : j ≤ N) : f j-4*(j:ℤ)  ≤  f a-4*(a:ℤ) :=
    maximal _ (mem_range.mpr (by omega))
  have b0 : 0 ≤ b := sub_nonneg.mpr (mono a (a+1) (by omega) (by omega))
  have b4 : b ≤ 4 := by have := endpt (a+1) (by omega);dsimp [b];push_cast at *;omega
  let g:ℕ → ℤ := fun i => f i-(f a+b*((i:ℤ)-a))
  have gdiv : preserves N g := by
    intro i j hij hj
    obtain ⟨v,hv⟩:=divs i j hij hj
    refine ⟨v-b,?_⟩
    dsimp [g];linear_combination hv
  have ga : g a=0 := by simp [g]
  have ga1 : g (a+1)=0 := by simp [g,b]
  have tail (i : ℕ) (hlo : a+6 ≤ i) (hi : i ≤ N) : g i=0 := by
    let j:ℤ := (i:ℤ)-a
    have j6 : 6 ≤ j := by dsimp [j];omega
    have d:=gdiv a i (by omega) hi
    have e:=gdiv (a+1) i (by omega) hi
    rw [ga,sub_zero] at d
    rw [ga1,sub_zero,Nat.cast_add,Nat.cast_one] at e
    apply consecutive_zero (m:=j) d
    · simpa only [j,sub_add_eq_sub_sub] using e
    · have hmono:=mono a i (by omega) hi
      have top:=endpt i hi
      have lo : 0 ≤ b*j := mul_nonneg b0 (by omega)
      have up : b*j ≤ 4*j := mul_le_mul_of_nonneg_right b4 (by omega)
      have size : 4*j  <  j*(j-1) := by nlinarith [mul_pos (show 0 < j by omega) (show 0 < j-5 by omega)]
      change |f i-(f a+b*j)| < _
      apply abs_lt.mpr
      dsimp [j] at *
      constructor <;> linarith
  have allzero (i : ℕ) (hi : i ≤ N) : g i=0 := by
    induction h : N-i using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases late : a+6 ≤ i
      · exact tail i late hi
      have next : g (i+1)=0 := ih (N-(i+1)) (by omega) _ (by omega) rfl
      let m:ℤ := (N:ℤ)-i
      have m9 : 9 ≤ m := by dsimp [m];omega
      have pe : (p:ℤ)  ≤  4*m+25 := by dsimp [m];omega
      have big : (p:ℤ)+3  <  m*(m-1) := by
        nlinarith [mul_nonneg (show 0 ≤ m-9 by omega) (show 0 ≤ m+4 by omega)]
      have dn:=gdiv i N hi le_rfl
      have dp:=gdiv i (N-1) (by omega) (by omega)
      rw [tail N (by omega) le_rfl,zero_sub] at dn
      rw [tail (N-1) (by omega) (by omega),zero_sub,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at dp
      have zero : -(g i)=0 := by
        apply consecutive_zero (m:=m) dn
        · simpa only [m,show (N:ℤ)-1-i=N-i-1 by ring] using dp
        · have fi:=bounded i hi
          have fj:=bounded (i+1) (by omega)
          have diff : g (i+1)-g i=f (i+1)-f i-b := by dsimp [g];ring
          rw [next] at diff
          rw [abs_neg];apply abs_lt.mpr
          constructor <;> linarith
      omega
  have base:=allzero 0 (by omega)
  simp only [g,f0,Nat.cast_zero] at base
  refine ⟨b,b0,b4,fun i hi => ?_⟩
  have eq:=allzero i hi
  dsimp [g] at eq
  linear_combination eq-base

/-- Coordinate of the chosen hole in each row to the left of a pivot. -/
structure Rows (p s : ℕ) (H : Finset ℕ) where
  pos : ℕ → ℕ
  lo : ∀ i < s, i*p ≤ pos i
  hi : ∀ i < s, pos i < (i+1)*p
  mem : ∀ i < s, pos i ∈ H
  only : ∀ i < s, ∀ x ∈ H, i*p ≤ x → x < (i+1)*p → x=pos i

lemma rows_exist {p s : ℕ} {H : Finset ℕ} (hp : 1 < p) (hs : s < p)
    (hf : hits p H) (hc : H.card ≤ p) (pivot : s*p ∈ H) : Nonempty (Rows p s H) := by
  have existsHole (i : ℕ) (hi : i < s) : ∃ x ∈ H, i*p ≤ x ∧ x < (i+1)*p := by
    have lim:=Nat.mul_le_mul_right p (show i+1 ≤ p-1 by omega)
    rw [Nat.succ_mul] at lim
    obtain ⟨j,hj,hm⟩:=hf (i*p) 1 (by omega) (by simpa using (show i*p+(p-1)≤(p-1)*p by omega))
    exact ⟨_,hm,by simp,by simp [Nat.succ_mul];omega⟩
  classical
  let x:=fun i => if hi : i < s then (existsHole i hi).choose else 0
  have prop i (hi : i < s) : x i ∈ H ∧ i*p ≤ x i ∧ x i < (i+1)*p := by
    simpa [x,hi] using (existsHole i hi).choose_spec
  refine ⟨⟨x,fun i hi => (prop i hi).2.1,fun i hi => (prop i hi).2.2,
    fun i hi => (prop i hi).1,?_⟩⟩
  intro i hi y hy hyl hyu
  exact same_block hp hf hc hi hs pivot hy (prop i hi).1 hyl hyu (prop i hi).2.1 (prop i hi).2.2

lemma Rows.locate {p s : ℕ} {H : Finset ℕ} (X : Rows p s H) (hp : 0 < p)
    {x : ℕ} (hx : x ∈ H) (bound : x < s*p) : x=X.pos (x/p) := by
  have row : x/p < s := (Nat.div_lt_iff_lt_mul hp).mpr bound
  exact X.only _ row _ hx (Nat.div_mul_le_self ..) ((Nat.div_lt_iff_lt_mul hp).mp (by omega : x/p < x/p+1))

lemma Rows.gap {p s : ℕ} {H : Finset ℕ} (X : Rows p s H) (hp : 1 < p)
    (hs : s < p) (hf : hits p H) {i : ℕ} (hi : i+1 < s) : X.pos (i+1) ≤ X.pos i+p := by
  have lo:=X.lo i (by omega)
  have hu:=X.hi i (by omega)
  have bound:=Nat.mul_le_mul_right p (show i+2 ≤ p-1 by omega)
  have eq : (i+2)*p=i*p+p+p := by ring
  rw [eq] at bound
  rw [Nat.succ_mul] at hu
  obtain ⟨j,hj,hm⟩:=hf (X.pos i+1) 1 (by omega) (by omega)
  simp only [Nat.mul_one] at hm
  by_cases h : X.pos i+1+j < (i+1)*p
  · have := X.only i (by omega) _ hm (by omega) h;omega
  · have := X.only (i+1) hi _ hm (by omega) (by rw [show (i+1+1)*p=i*p+p+p by ring];omega)
    omega

/-- The d chosen holes in any d consecutive rows give a permutation mod d. -/
lemma Rows.window {p s : ℕ} {H : Finset ℕ} (X : Rows p s H) (hp : 1 < p)
    (hs : s < p) (hf : hits p H) {i d : ℕ} (hd : 0 < d) (fit : i+d ≤ s) :
    Function.Bijective (fun j : Fin d => (⟨X.pos (i+j)%d,Nat.mod_lt _ hd⟩ : Fin d)) := by
  apply Finite.surjective_iff_bijective.mp
  intro r
  let : NeZero d := ⟨by omega⟩
  let z : ZMod d := (r.val:ZMod d)-(i*p:ℕ)
  have zr:=ZMod.val_lt z
  let start:=i*p+z.val
  have hprod := Nat.mul_le_mul_right p fit
  have hg := Nat.mul_le_mul_right p (show s ≤ p-1 by omega)
  have aeq : (i+d)*p=i*p+d*p := by ring
  have ee : (p-1)*d+d=d*p := by
    rw [←Nat.succ_mul,show (p-1).succ=p by omega,Nat.mul_comm]
  have bound : start+(p-1)*d < (i+d)*p := by dsimp [start];omega
  obtain ⟨k,hk,hm⟩:=hf start d hd (by omega)
  let x:=start+k*d
  have hx : x ∈ H := hm
  have mx := Nat.mul_le_mul_right d (show k ≤ p-1 by omega)
  have xl : i*p ≤ x := by dsimp [x,start];omega
  have xu : x < (i+d)*p := by dsimp [x];omega
  have u : x/p < i+d := (Nat.div_lt_iff_lt_mul (by omega)).mpr xu
  have l : i ≤ x/p := (Nat.le_div_iff_mul_le (by omega)).mpr xl
  refine ⟨⟨x/p-i,by omega⟩,Fin.ext ?_⟩
  change X.pos (i+(x/p-i))%d=r.val
  rw [show i+(x/p-i)=x/p by omega,←X.locate (by omega) hx (by omega)]
  have eq : (x:ZMod d)=r.val := by
    dsimp [x,start];push_cast
    rw [ZMod.natCast_zmod_val];simp [z]
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt r.isLt] using congrArg ZMod.val eq

lemma Rows.congruent {p s : ℕ} {H : Finset ℕ} (X : Rows p s H) (hp : 1 < p)
    (hs : s < p) (hf : hits p H) {i d : ℕ} (hd : 0 < d) (fit : i+d < s) :
    X.pos (i+d)%d=X.pos i%d := by
  obtain ⟨j,ej⟩ := (X.window hp hs hf hd (show (i+1)+d ≤ s by omega)).2
    (⟨X.pos i%d,Nat.mod_lt _ hd⟩ : Fin d)
  have eq := congrArg Fin.val ej
  change X.pos (i+1+j.val)%d=X.pos i%d at eq
  have jj:=j.isLt
  by_cases top : j.val+1=d
  · simpa only [show i+1+j.val=i+d by omega] using eq
  have first:= (X.window hp hs hf hd (show i+d ≤ s by omega)).1
  let a:Fin d:=⟨j.val+1,by omega⟩
  let b:Fin d:=⟨0,hd⟩
  have e : a=b := first (Fin.ext (show X.pos (i+(j.val+1))%d=X.pos (i+0)%d by
    simpa only [Nat.add_zero,show i+(j.val+1)=i+1+j.val by omega] using eq))
  have := congrArg Fin.val e
  change j.val+1=0 at this
  omega

lemma Rows.linear {p s : ℕ} {H : Finset ℕ} (X : Rows p s H) (hp : 59 ≤ p)
    (hs : s < p) (long : p ≤ 2*s+1) (hf : hits p H) :
    ∃ d, p-4 ≤ d ∧ d ≤ p ∧ ∀ i < s, X.pos i = X.pos 0+i*d := by
  let f := fun i : ℕ => (X.pos 0 : ℤ) - ((X.pos i:ℤ)-(i:ℤ)*p)
  have mono {i j : ℕ} (le : i ≤ j) (hj : j < s) : f i ≤ f j := by
    induction j,le using Nat.le_induction with
    | base => rfl
    | succ j le ih =>
      have step:=X.gap (by omega) hs hf hj
      apply (ih (by omega)).trans
      dsimp [f]
      linarith only [show (X.pos (j+1):ℤ) ≤ X.pos j+p by exact_mod_cast step]
  have zero : f 0=0 := by simp [f]
  have bound (i : ℕ) (hi : i ≤ s-1) : 0 ≤ f i ∧ f i < (p:ℤ) := by
    have a:=mono (show 0 ≤ i by omega) (by omega)
    rw [zero] at a
    have l := X.lo i (by omega)
    have u := X.hi 0 (by omega)
    simp only [zero_add,one_mul] at u
    refine ⟨a,?_⟩
    dsimp [f];linarith only [show (i:ℤ)*p ≤ X.pos i by exact_mod_cast l,show (X.pos 0:ℤ)<p by exact_mod_cast u]
  have divs : preserves (s-1) f := by
    intro i j le hj
    by_cases eq : i=j
    · simp [eq]
    have he:=X.congruent (by omega) hs hf (i:=i) (d:=j-i) (by omega) (by omega)
    rw [show i+(j-i)=j by omega] at he
    have dg := Nat.modEq_iff_dvd.mp (show X.pos j ≡ X.pos i [MOD j-i] from he)
    rw [Nat.cast_sub le] at dg
    obtain ⟨k,hk⟩:=dg
    refine ⟨k+p,?_⟩
    dsimp [f];linear_combination hk
  obtain ⟨b,b0,b4,hb⟩:=affine_long (N:=s-1) hp (by omega) f zero bound
    (fun _ _ le hi => mono le (by omega)) divs
  let d:=p-b.toNat
  have cast : (d:ℤ)=(p:ℤ)-b := by dsimp [d];rw [Nat.cast_sub (by omega),Int.toNat_of_nonneg b0]
  refine ⟨d,by omega,by omega,?_⟩
  intro i hi
  have eq:=hb i (by omega)
  have goal : (X.pos i:ℤ)=X.pos 0+(i:ℤ)*d := by
    dsimp [f] at eq;rw [cast];linear_combination -eq
  exact_mod_cast goal

lemma cover_residues {p d : ℕ} {H : Finset ℕ} (hf : hits p H) (hd : 0 < d) (less : d < p) :
    range d ⊆ H.image (·%d) := by
  intro r hr
  have hr':=mem_range.mp hr
  have top:=Nat.mul_le_mul_right p (show d ≤ p-1 by omega)
  have e : (p-1)*d+d=d*p := by rw [←Nat.succ_mul,show (p-1).succ=p by omega,Nat.mul_comm]
  obtain ⟨k,hk,hm⟩:=hf r d hd (by omega)
  exact mem_image.mpr ⟨_,hm,by simp [Nat.add_mod,Nat.mod_eq_of_lt hr']⟩

theorem Rows.constant {p s : ℕ} {H : Finset ℕ} (X : Rows p s H) (hp : 59 ≤ p)
    (hs : s < p) (long : p ≤ 2*s+1) (hf : hits p H) (hc : H.card ≤ p) :
    ∀ i < s, X.pos i=X.pos 0+i*p := by
  obtain ⟨d,low,high,eq⟩:=X.linear hp hs long hf
  suffices d=p by simpa [this] using eq
  by_contra hn
  let A:=(range s).image X.pos
  have inj : Set.InjOn X.pos (range s : Finset ℕ) := by
    intro i hi j hj e
    have a:=eq i (mem_range.mp hi)
    have b:=eq j (mem_range.mp hj)
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)
  have cardA : A.card=s := by simp [A,card_image_of_injOn inj]
  have sub : A ⊆ H := by
    intro x hx;obtain ⟨i,hi,rfl⟩:=mem_image.mp hx;exact X.mem _ (mem_range.mp hi)
  have sur:=cover_residues hf (by omega : 0 < d) (by omega : d < p)
  have small : H.image (·%d) ⊆ insert (X.pos 0%d) ((H\A).image (·%d)) := by
    intro v hv;obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
    by_cases ha : x ∈ A
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      rw [eq i (mem_range.mp hi),Nat.add_mul_mod_self_right]
      exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hx,ha⟩,rfl⟩)
  have bound:=card_le_card (sur.trans small)
  have insertBound:=card_insert_le (X.pos 0%d) ((H\A).image (·%d))
  have im:=card_image_le (s:=H\A) (f:=fun x=>x%d)
  have rem:=card_sdiff_of_subset sub
  rw [card_range] at bound
  omega

def reflected (B : ℕ) (H : Finset ℕ) := H.image (fun x => B-x)

lemma reflected_mem {B : ℕ} {H : Finset ℕ} {x : ℕ} (hx : x ≤ B) (inside : ∀ y ∈ H, y ≤ B) :
    B-x ∈ reflected B H ↔ x ∈ H := by
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩:=mem_image.mp h
    have le:=inside y hy
    change B-y=B-x at eq
    rwa [show y=x by omega] at hy
  · intro h
    exact mem_image.mpr ⟨_,h,rfl⟩

lemma reflect_hits {p : ℕ} {H : Finset ℕ} (hf : hits p H) :
    hits p (reflected ((p-1)*p) H) := by
  intro a d hd fit
  let B:=(p-1)*p
  let a':=B-(a+(p-1)*d)
  have rev : a'+(a+(p-1)*d)=B := Nat.sub_add_cancel fit
  obtain ⟨i,hi,hm⟩:=hf a' d hd (by dsimp [B] at rev;omega)
  refine ⟨p-1-i,by omega,mem_image.mpr ⟨_,hm,?_⟩⟩
  have eq : (p-1-i)*d+i*d=(p-1)*d := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  change B-(a'+i*d)=a+(p-1-i)*d
  omega

lemma fiber_bounds {p r x : ℕ} (hp : 1 < p) (hr : r < p) (hx : x ∈ fiber p r) :
    x ≤ (p-1)*p := by
  obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
  have hj':=mem_range.mp hj
  by_cases hz : r=0
  · subst r
    simp at hj'
    simpa using Nat.mul_le_mul_right p (show j ≤ p-1 by omega)
  · rw [if_neg hz] at hj'
    have top:=Nat.mul_le_mul_right p (show j+1 ≤ p-1 by omega)
    rw [Nat.succ_mul] at top
    omega

lemma fiber_of_reflected {p r : ℕ} {H : Finset ℕ} (hp : 1 < p) (hr : r < p)
    (inside : ∀ x ∈ H, x ≤ (p-1)*p) (full : fiber p r ⊆ reflected ((p-1)*p) H) :
    ∃ t < p, fiber p t ⊆ H := by
  let B:=(p-1)*p
  have rb : r ≤ B := by
    have hh:=Nat.mul_le_mul_right p (show 1 ≤ p-1 by omega)
    dsimp [B];omega
  let t:=(B-r)%p
  have ht : t < p := Nat.mod_lt _ (by omega)
  refine ⟨t,ht,?_⟩
  intro x hx
  have xb : x ≤ B := fiber_bounds hp ht hx
  have eq:=(mem_fiber hp ht xb).mp hx
  have d:=Nat.modEq_iff_dvd.mp (show x ≡ B-r [MOD p] from eq)
  have dr : (p:ℤ) ∣ ((B-x:ℕ):ℤ)-r := by
    rw [Nat.cast_sub rb] at d
    rw [Nat.cast_sub xb]
    convert d using 1;ring
  have residue : (B-x)%p=r := by
    have u := Nat.modEq_iff_dvd.mpr dr
    exact (show (B-x)%p=r%p from u.symm).trans (Nat.mod_eq_of_lt hr)
  have mirror := full ((mem_fiber hp hr (by change B-x ≤ B;omega)).mpr residue)
  exact (reflected_mem xb inside).mp mirror

lemma large_lcm (q : ℕ) (hq : 29 ≤ q) : (q*(2*q+1))^2 < Nat.lcmUpto q := by
  have powBound (n : ℕ) (hn : 29 ≤ n) : 18*n^5 < 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le hn
      rw [pow_succ (2:ℕ)]
      nlinarith only [ih,show 18*((29+t)+1)^5 ≤ 2*(18*(29+t)^5) by
        ring_nf
        omega]
  have h:=Chebyshev.two_pow_le_mul_lcmUpto q
  have z:=powBound q hq
  by_contra! small
  have up:=Nat.mul_le_mul_left (q+1) small
  have est : (q+1)*(q*(2*q+1))^2 ≤ 18*q^5 := by
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le hq
    ring_nf
    omega
  omega

lemma long_left_fiber {p s : ℕ} {H : Finset ℕ} (hp : p.Prime) (hp59 : 59 ≤ p)
    (hs : s < p) (long : p ≤ 2*s+1) (hf : hits p H) (hc : H.card ≤ p)
    (inside : ∀ x ∈ H, x ≤ (p-1)*p) (pivot : s*p ∈ H) : ∃ r < p, fiber p r ⊆ H := by
  obtain ⟨X⟩:=rows_exist hp.one_lt hs hf hc pivot
  have flat:=X.constant hp59 hs long hf hc
  let B:=(p-1)*p
  let r:=X.pos 0
  have hr : r < p := by simpa [r] using X.hi 0 (by omega)
  have pre (i : ℕ) (hi : i < s) : r+i*p ∈ H := (flat i hi) ▸ X.mem i hi
  refine ⟨r,hr,?_⟩
  by_contra nonfull
  have bad : ∃ j, r+j*p ≤ B ∧ r+j*p ∉ H := by
    obtain ⟨x,hx,hmiss⟩:=Finset.not_subset.mp nonfull
    have xb:=fiber_bounds hp.one_lt hr hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hx
    exact ⟨j,by dsimp [B];omega,by rwa [Nat.add_comm]⟩
  classical
  let j:=Nat.find bad
  obtain ⟨hit,miss⟩:=Nat.find_spec bad
  change r+j*p ≤ B at hit
  change r+j*p ∉ H at miss
  have past : s ≤ j := by by_contra! small;exact miss (pre j small)
  let q:=p/2
  have odd:=hp.odd_of_ne_two (by omega)
  have pq : p=2*q+1 := by obtain ⟨v,hv⟩:=odd;dsimp [q];omega
  have hq : 29 ≤ q := by omega
  have qj : q ≤ j := by omega
  let a:=B-(r+j*p)
  have sumA : a+(r+j*p)=B := Nat.sub_add_cancel hit
  have endOK : a+q*p ≤ B := by have := Nat.mul_le_mul_right p qj;omega
  have absent : a ∉ reflected B H := fun hin => miss ((reflected_mem hit inside).mp hin)
  have run (i : ℕ) (one : 0 < i) (le : i ≤ q) : a+i*p ∈ reflected B H := by
    have eq : (j-i)*p+i*p=j*p := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    have hb : r+(j-i)*p ≤ B := by omega
    have mem : r+(j-i)*p ∈ H := by
      by_contra hn
      exact Nat.find_min bad (show j-i < j by omega) ⟨hb,hn⟩
    rw [show a+i*p=B-(r+(j-i)*p) by omega]
    exact (reflected_mem hb inside).mpr mem
  have h:=column_lcm_bound hp (reflect_hits hf) (card_image_le.trans hc)
    (by omega : 0 < q) endOK absent run
  have opp:=large_lcm q hq
  rw [←pq] at opp
  omega

/-- The converse to Remark 2.10 for every prime from 59 onward. -/
theorem general_converse {p : ℕ} (hp : p.Prime) (hp59 : 59 ≤ p)
    {H : Finset ℕ} (hf : hits p H) (hc : H.card ≤ p) :
    ∃ r < p, ∃ t < p, H=proposed p r t := by
  let B:=(p-1)*p
  let A:=H.filter (· ≤ B)
  have sub : A ⊆ H := filter_subset _ _
  have ha : A.card ≤ p := (card_le_card sub).trans hc
  have inside : ∀ x ∈ A, x ≤ B := fun _ hx => (mem_filter.mp hx).2
  have coverA : hits p A := by
    intro a d hd fit
    obtain ⟨i,hi,h⟩:=hf a d hd fit
    have le:=Nat.mul_le_mul_right d (show i ≤ p-1 by omega)
    exact ⟨i,hi,mem_filter.mpr ⟨h,by dsimp [B];omega⟩⟩
  obtain ⟨s,hs,hm⟩:=coverA 0 p (by omega) (by simp)
  simp only [zero_add] at hm
  have full : ∃ r < p, fiber p r ⊆ A := by
    by_cases long : p ≤ 2*s+1
    · exact long_left_fiber hp hp59 hs long coverA ha inside hm
    let s':=p-1-s
    have e : s'*p+s*p=B := by dsimp [s',B];rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    have pv : s'*p ∈ reflected B A := mem_image.mpr ⟨_,hm,by omega⟩
    have ins : ∀ x ∈ reflected B A, x ≤ B := by
      intro x hx;obtain ⟨y,_,rfl⟩:=mem_image.mp hx;omega
    obtain ⟨r,hr,h⟩:=long_left_fiber hp hp59 (show s' < p by dsimp [s'];omega)
      (show p ≤ 2*s'+1 by dsimp [s'];omega) (reflect_hits coverA) (card_image_le.trans ha) ins pv
    exact fiber_of_reflected hp.one_lt hr inside h
  obtain ⟨r,hr,whole⟩:=full
  exact ⟨r,hr,classify_of_fiber hp.one_lt hf hc hr (whole.trans sub)⟩

end MixedRigidity
#print axioms MixedRigidity.cover
#print axioms MixedRigidity.family_injective
#print axioms MixedRigidity.family_card
#print axioms MixedRigidity.column_lcm_bound
#print axioms MixedRigidity.two_column_runs
#print axioms MixedRigidity.affine_long
#print axioms MixedRigidity.Rows.constant
#print axioms MixedRigidity.general_converse
