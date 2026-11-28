import Mathlib

/-!
# Degrees in the hypergraph of arithmetic progressions

Research contribution for the Left to Solve Erdős 142 event, 2026-11-28.
Agent: Codex (gpt-6.2-astra), owner: @physbuzz.

Source: T. Ahmed, J. Dybizbański and H. Snevily, Unique Sequences Containing
No k-Term Arithmetic Progressions, Electronic Journal of Combinatorics 20 (2013), P29.
https://doi.org/10.37236/3007

The interval is indexed by 0 through L. For length K+1, fixing a position in
a progression gives a number of choices of positive common difference.
We group a position with its reflection in the progression. This is the
incidence count from Observation 1. Each positive difference in a slot corresponds
to a unique progression containing the point at that slot. The length and the
point therefore determine a bijection between incidences and the pairs counted
in the sum. The interval in the paper has n = L+1 points and k = K+1.

For odd length k = 2h+1 the paired terms on the left half can each decrease
by at most one as the point moves right. The central term increases by the
quotient of the distance by h, up to rounding. A fixed degree therefore occurs
at most h(h+1) times on either half. This proves the paper's Conjecture 2 with
the stronger bound (k²−1)/2.

For Conjecture 1, choose a common multiple P of 1 through K. In a fixed
residue class modulo P, moving toward the centre preserves the two-floor
upper bound for each reflected pair while increasing the middle term when
present. Near the centre each pair attains its upper bound. Increasing L
by 2P translates the central candidates by P and increases every candidate
by the same amount. The theorem peak_shift gives the period, increment and
threshold explicitly. These results concern incidence degrees and finite
covering bounds; the asymptotic formula for the extremal set size is open.
-/
namespace APDegrees
open Finset

def pair (L K j a : ℕ) : ℕ :=
  if j = 0 then a / K + (L-a) / K
  else a / (K-j) + min (a/j) ((L-a)/(K-j))

def oddHalf (L h a : ℕ) : ℕ :=
  (∑ j ∈ range h, pair L (2*h) j a) + a/h

def oddDegree (L h x : ℕ) : ℕ := oddHalf L h (min x (L-x))

theorem rounded (L a d : ℕ) (ha : a ≤ L) (hd : 0 < d) :
    a/d + (L-a)/d ≤ L/d ∧ L/d ≤ a/d + (L-a)/d + 1 := by
  have he : a+(L-a) = L := by omega
  have hh := Nat.add_div (a := a) (b := L-a) hd
  rw [he] at hh
  split at hh <;> omega

theorem pair_almost_mono (L K j a b : ℕ) (hj : j < K)
    (hab : a ≤ b) (hb : b ≤ L) : pair L K j a ≤ pair L K j b + 1 := by
  by_cases h : j = 0
  · subst j
    change a/K + (L-a)/K ≤ b/K + (L-b)/K + 1
    have f := rounded L a K (by omega) (by omega)
    have g := rounded L b K hb (by omega)
    omega
  · simp only [pair,if_neg h]
    have ma : a/(K-j) ≤ b/(K-j) := Nat.div_le_div_right hab
    have mb : a/j ≤ b/j := Nat.div_le_div_right hab
    have f := rounded L a (K-j) (by omega) (by omega)
    have g := rounded L b (K-j) hb (by omega)
    omega

theorem level_diameter {L h a b : ℕ} (hh : 0 < h) (hab : a ≤ b) (hb : b ≤ L)
    (hv : oddHalf L h a = oddHalf L h b) : b-a < (h+1)*h := by
  have hs : (∑ j ∈ range h, pair L (2*h) j a) ≤
      (∑ j ∈ range h, pair L (2*h) j b) + h := by
    calc
      _ ≤ ∑ j ∈ range h, (pair L (2*h) j b + 1) := by
        apply sum_le_sum
        intro i hi
        exact pair_almost_mono _ _ _ _ _ (by have := mem_range.mp hi; omega) hab hb
      _ = _ := by simp [sum_add_distrib]
  have hq := Nat.div_add_div_le_add_div (x := b-a) (y := a) (z := h)
  rw [Nat.sub_add_cancel hab] at hq
  unfold oddHalf at hv
  apply (Nat.div_lt_iff_lt_mul hh).mp
  omega

theorem half_level_card (L h v : ℕ) (hh : 0 < h) :
    ((range (L/2+1)).filter fun a => oddHalf L h a = v).card ≤ (h+1)*h := by
  let S := (range (L/2+1)).filter fun a => oddHalf L h a = v
  change S.card ≤ _
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have ha : a ∈ S := S.min'_mem hS
    have sub : S ⊆ Ico a (a+(h+1)*h) := by
      intro b hb
      have ab : a ≤ b := S.min'_le b hb
      have hpa := mem_filter.mp ha
      have hpb := mem_filter.mp hb
      have : b-a < (h+1)*h := level_diameter hh ab
        (by have := mem_range.mp hpb.1; omega) (hpa.2.trans hpb.2.symm)
      exact mem_Ico.mpr ⟨ab,by omega⟩
    simpa using card_le_card sub
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

theorem odd_level_card (L h v : ℕ) (hh : 0 < h) :
    ((range (L+1)).filter fun x => oddDegree L h x = v).card ≤ 2*((h+1)*h) := by
  let S := (range (L/2+1)).filter fun a => oddHalf L h a = v
  have sub : (range (L+1)).filter (fun x => oddDegree L h x = v) ⊆
      S ∪ S.image (fun x => L-x) := by
    intro x hx
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    have hxL := mem_range.mp hx
    unfold oddDegree at hv
    by_cases h : x ≤ L-x
    · rw [min_eq_left h] at hv
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hv⟩)
    · rw [min_eq_right (by omega)] at hv
      apply mem_union_right
      exact mem_image.mpr ⟨L-x,mem_filter.mpr ⟨mem_range.mpr (by omega),hv⟩,by omega⟩
  have hs : S.card ≤ (h+1)*h := half_level_card L h v hh
  have hu := Finset.card_union_le S (S.image (fun x => L-x))
  have hi := Finset.card_image_le (s := S) (f := fun x => L-x)
  have := Finset.card_le_card sub
  omega


/-- Choices of the positive common difference when the specified point has
position j in a progression with K gaps, with a and b positions on its sides. -/
def slot (K j a b : ℕ) : ℕ :=
  if j=0 then b/K else if j=K then a/K else min (a/j) (b/(K-j))

def degree (L K x : ℕ) : ℕ := ∑ j ∈ range (K+1), slot K j x (L-x)

theorem slot_card {K j a b : ℕ} (hK : 0<K) (hj : j≤K) :
    ((Icc 1 (a+b)).filter fun d => j*d ≤ a ∧ (K-j)*d ≤ b).card = slot K j a b := by
  have hbnd (d : ℕ) (hp : j*d ≤ a ∧ (K-j)*d ≤ b) : d ≤ a+b := by
    have he : j*d+(K-j)*d = K*d := by rw [←Nat.add_mul,Nat.add_sub_of_le hj]
    have hh := Nat.mul_le_mul_right d (show 1 ≤ K by omega)
    simp only [Nat.one_mul] at hh
    omega
  have he : (Icc 1 (a+b)).filter (fun d => j*d ≤ a ∧ (K-j)*d ≤ b) = Icc 1 (slot K j a b) := by
    ext d
    simp only [mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,h₁,h₂⟩
      refine ⟨hd,?_⟩
      by_cases h0 : j=0
      · subst j
        simpa [slot,Nat.le_div_iff_mul_le hK,Nat.mul_comm] using h₂
      by_cases htop : j=K
      · subst j
        simpa [slot,hK.ne',Nat.le_div_iff_mul_le hK,Nat.mul_comm] using h₁
      · simp [slot,h0,htop,Nat.le_div_iff_mul_le (show 0<j by omega),
            Nat.le_div_iff_mul_le (show 0<K-j by omega),Nat.mul_comm] at *
        exact ⟨h₁,h₂⟩
    · rintro ⟨hd,hu⟩
      have hp : j*d≤a ∧ (K-j)*d≤b := by
        by_cases h0 : j=0
        · subst j
          simpa [slot,Nat.le_div_iff_mul_le hK,Nat.mul_comm] using hu
        by_cases htop : j=K
        · subst j
          simpa [slot,hK.ne',Nat.le_div_iff_mul_le hK,Nat.mul_comm] using hu
        · simpa [slot,h0,htop,le_min_iff,Nat.le_div_iff_mul_le (show 0<j by omega),
            Nat.le_div_iff_mul_le (show 0<K-j by omega),Nat.mul_comm] using hu
      exact ⟨⟨hd,hbnd d hp⟩,hp⟩
  rw [he,Nat.card_Icc];omega

theorem slot_reflect {K j a b : ℕ} (hj : j ≤ K) (hK : 0<K) :
    slot K (K-j) b a = slot K j a b := by
  by_cases h0 : j=0
  · subst j;simp [slot,hK.ne']
  by_cases htop : j=K
  · subst j;simp [slot,hK.ne']
  have hz : K-j ≠ 0 := by omega
  have hne : K-j ≠ K := by omega
  simp [slot,h0,htop,hz,hne,Nat.sub_sub_self hj,min_comm]

theorem degree_reflect {L K x : ℕ} (hx : x≤L) (hK : 0<K) :
    degree L K (L-x) = degree L K x := by
  unfold degree
  rw [←sum_range_reflect (fun j => slot K j (L-x) (L-(L-x))) (K+1)]
  apply sum_congr rfl
  intro j hj
  simp only [Nat.add_sub_cancel,Nat.sub_sub_self hx]
  exact slot_reflect (by have := mem_range.mp hj;omega) hK

theorem slot_pair {L K j a : ℕ} (ha : a≤L-a) (hj : j<K-j) :
    slot K j a (L-a) + slot K (K-j) a (L-a) = pair L K j a := by
  have hK : 0<K := by omega
  have hjK : j≤K := by omega
  rw [slot_reflect (a := L-a) (b := a) hjK hK]
  by_cases h0 : j=0
  · subst j;simp [slot,pair,Nat.add_comm]
  have htop : j≠K := by omega
  have hmin : a/(K-j) ≤ (L-a)/j := Nat.div_le_div ha (by omega) h0
  simp [slot,pair,h0,htop,min_eq_right hmin,Nat.add_comm]

theorem sum_odd_pairs (h : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (2*h+1), f j =
      (∑ j ∈ range h, (f j+f (2*h-j))) + f h := by
  rw [show 2*h+1 = (h+1)+h by omega,sum_range_add,sum_range_succ,sum_add_distrib]
  have he : (∑ j ∈ range h, f (2*h-j)) = ∑ j ∈ range h, f (h+1+j) := by
    rw [←sum_range_reflect (fun j => f (h+1+j)) h]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    congr 1;omega
  rw [he]
  omega

theorem degree_odd (L h x : ℕ) (hh : 0<h) (hx : x≤L) :
    degree L (2*h) x = oddDegree L h x := by
  have left (a : ℕ) (ha : a≤L-a) : degree L (2*h) a = oddHalf L h a := by
    unfold degree oddHalf
    rw [sum_odd_pairs]
    have mid : slot (2*h) h a (L-a) = a/h := by
      have he : 2*h-h=h := by omega
      simp [slot,hh.ne',show h≠2*h by omega,he,min_eq_left (Nat.div_le_div_right ha)]
    rw [mid]
    congr 1
    apply sum_congr rfl
    intro j hj
    exact slot_pair ha (by have := mem_range.mp hj;omega)
  unfold oddDegree
  by_cases ha : x ≤ L-x
  · rw [min_eq_left ha]; exact left x ha
  · rw [min_eq_right (by omega),←degree_reflect hx (by omega : 0<2*h)]
    exact left (L-x) (by omega)

theorem actual_odd_levels (L h v : ℕ) (hh : 0<h) :
    ((range (L+1)).filter fun x => degree L (2*h) x = v).card ≤ 2*((h+1)*h) := by
  have he : (range (L+1)).filter (fun x => degree L (2*h) x = v) =
      (range (L+1)).filter (fun x => oddDegree L h x = v) := by
    apply filter_congr
    intro x hx
    rw [degree_odd _ _ _ hh (by have := mem_range.mp hx;omega)]
  rw [he]
  exact odd_level_card L h v hh


def half (L K a : ℕ) : ℕ :=
  (∑ j ∈ range ((K+1)/2), pair L K j a) + if K%2=0 then a/(K/2) else 0

theorem degree_even_left (L h a : ℕ) (ha : a≤L-a) :
    degree L (2*h+1) a = half L (2*h+1) a := by
  have hmod : (2*h+1)%2 ≠ 0 := by omega
  have hdiv : (2*h+1+1)/2 = h+1 := by omega
  unfold degree half
  rw [if_neg hmod,Nat.add_zero,hdiv]
  rw [show 2*h+1+1 = (h+1)+(h+1) by omega,sum_range_add]
  simp only [Nat.add_zero]
  rw [←sum_range_reflect (fun j => slot (2*h+1) (h+1+j) a (L-a)) (h+1)]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hlt := mem_range.mp hj
  have he : h+1+(h+1-1-j) = 2*h+1-j := by omega
  rw [he]
  exact slot_pair ha (by omega)

theorem degree_half (L K a : ℕ) (hK : 2≤K) (ha : a≤L-a) :
    degree L K a = half L K a := by
  have cs : K=2*(K/2) ∨ K=2*(K/2)+1 := by omega
  rcases cs with he|he
  · let h := K/2
    change K=2*h at he
    have hh : 0<h := by dsimp [h];omega
    rw [he,degree_odd _ _ _ hh (by omega)]
    have hmod : (2*h)%2=0 := by omega
    have hdiv : (2*h+1)/2=h := by omega
    have hdiv' : 2*h/2=h := by omega
    simp [oddDegree,min_eq_left ha,oddHalf,half,hmod,hdiv,hdiv']
  · conv_lhs => rw [he]
    exact (degree_even_left L (K/2) a ha).trans (by conv_rhs => rw [he])

def relaxed (L K j a : ℕ) := a/(K-j)+(L-a)/(K-j)

theorem pair_le_relaxed (L K j a : ℕ) : pair L K j a ≤ relaxed L K j a := by
  by_cases h : j=0
  · subst j;simp [pair,relaxed]
  · simp [pair,relaxed,h]

theorem pair_central {L K j a W : ℕ} (hj : j<K-j) (hw : K*W≤a)
    (ha : L-a≤a+W) : pair L K j a = relaxed L K j a := by
  by_cases hz : j=0
  · subst j;simp [pair,relaxed]
  have hd : 0<K-j := by omega
  have hW : j*W≤a := (Nat.mul_le_mul_right W (show j≤K by omega)).trans hw
  have cross : (L-a)*j ≤ a*(K-j) := calc
    _ ≤ (a+W)*j := Nat.mul_le_mul_right j ha
    _ = a*j+j*W := by ring
    _ ≤ a*(j+1) := by rw [Nat.mul_add,Nat.mul_one];omega
    _ ≤ _ := Nat.mul_le_mul_left a (by omega)
  have hq : (L-a)/(K-j) ≤ a/j := by
    apply (Nat.le_div_iff_mul_le (show 0<j by omega)).mpr
    apply Nat.le_of_mul_le_mul_right (c := K-j) _ hd
    calc
      (L-a)/(K-j)*j*(K-j) = ((L-a)/(K-j)*(K-j))*j := by ring
      _ ≤ (L-a)*j := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ _ := cross
  simp [pair,relaxed,hz,min_eq_right hq]

theorem relaxed_same {L K j a b : ℕ} (hab : a≤b) (hb : b≤L) (hd : K-j ∣ b-a) :
    relaxed L K j a = relaxed L K j b := by
  have he : a+(b-a) = b := by omega
  have he' : L-b+(b-a) = L-a := by omega
  have x := Nat.add_div_of_dvd_left (a := a) hd
  have y := Nat.add_div_of_dvd_left (a := L-b) hd
  rw [he] at x
  rw [he'] at y
  unfold relaxed;omega

theorem centered_bounds {L K P : ℕ} (hL : (K+1)*(2*P+1) ≤ L/2)
    {r : ℕ} (hr : r<P) :
    K*(2*P+1) ≤ L/2-r ∧ L-(L/2-r) ≤ (L/2-r)+(2*P+1) := by
  rw [Nat.add_mul,Nat.one_mul] at hL
  omega

theorem centered_dominates {L K P a : ℕ} (hK : 2≤K) (hP : 0<P)
    (hdiv : ∀ d, 0<d → d≤K → d∣P)
    (hL : (K+1)*(2*P+1) ≤ L/2) (ha : a≤L/2) :
    ∃ r<P, half L K a ≤ half L K (L/2-r) := by
  let r := (L/2-a)%P
  have hr : r<P := Nat.mod_lt _ hP
  have hsmall : r ≤ L/2-a := Nat.mod_le _ _
  let b := L/2-r
  have hab : a≤b := by dsimp [b];omega
  have hb : b≤L := by dsimp [b];omega
  have hm := Nat.mod_add_div (L/2-a) P
  have hdiff : b-a=P*((L/2-a)/P) := by dsimp [b,r] at *;omega
  have hcen := centered_bounds hL hr
  refine ⟨r,hr,?_⟩
  unfold half
  apply Nat.add_le_add
  · apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hjK : j<K-j := by omega
    have dvd : K-j ∣ b-a := by
      rw [hdiff]
      exact dvd_mul_of_dvd_left (hdiv _ (by omega) (by omega)) _
    calc
      pair L K j a ≤ relaxed L K j a := pair_le_relaxed ..
      _ = relaxed L K j b := relaxed_same hab hb dvd
      _ = pair L K j b := (pair_central hjK hcen.1 hcen.2).symm
  · split <;> first | exact Nat.div_le_div_right hab | exact le_rfl

def jump (K P : ℕ) : ℕ :=
  (∑ j ∈ range ((K+1)/2), 2*(P/(K-j))) + if K%2=0 then P/(K/2) else 0

theorem centered_shift {L K P r : ℕ} (hK : 2≤K) (hr : r<P)
    (hdiv : ∀ d, 0<d → d≤K → d∣P) (hL : (K+1)*(2*P+1) ≤ L/2) :
    half (L+2*P) K ((L+2*P)/2-r) = half L K (L/2-r) + jump K P := by
  let a := L/2-r
  have cen := centered_bounds hL hr
  have hLP : (K+1)*(2*P+1) ≤ (L+2*P)/2 := by omega
  have cen' := centered_bounds hLP hr
  have small : r≤L/2 := by rw [Nat.add_mul,Nat.one_mul] at hL;omega
  have hshift : (L+2*P)/2-r = a+P := by dsimp [a];omega
  have hb : a≤L := by dsimp [a];omega
  have hother : L+2*P-(a+P) = (L-a)+P := by omega
  have sm : (∑ j ∈ range ((K+1)/2), pair (L+2*P) K j ((L+2*P)/2-r)) =
      (∑ j ∈ range ((K+1)/2), pair L K j a) +
      ∑ j ∈ range ((K+1)/2), 2*(P/(K-j)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hjK : j<K-j := by omega
    have hd := hdiv (K-j) (by omega) (by omega)
    rw [pair_central hjK cen'.1 cen'.2,pair_central hjK cen.1 cen.2]
    rw [relaxed,relaxed,hshift,hother,Nat.add_div_of_dvd_left hd,Nat.add_div_of_dvd_left hd]
    dsimp only [a]
    omega
  unfold half jump
  rw [sm,hshift]
  dsimp only [a]
  split
  · rw [Nat.add_div_of_dvd_left (hdiv (K/2) (by omega) (by omega))]
    omega
  · omega


def peak (L K : ℕ) := (range (L+1)).sup (degree L K)

theorem peak_eq_center {L K P : ℕ} (hK : 2≤K) (hP : 0<P)
    (hdiv : ∀ d, 0<d → d≤K → d∣P) (hL : (K+1)*(2*P+1) ≤ L/2) :
    peak L K = (range P).sup (fun r => half L K (L/2-r)) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    have hxL := mem_range.mp hx
    let a := min x (L-x)
    have ha : a≤L/2 := by dsimp [a];omega
    have he : degree L K x = half L K a := by
      by_cases h : x≤L-x
      · simpa [a,min_eq_left h] using degree_half L K x hK h
      · have ht := degree_half L K (L-x) hK (by omega)
        rw [←degree_reflect (by omega : x≤L) (by omega : 0<K)]
        simpa [a,min_eq_right (by omega : L-x≤x)] using ht
    obtain ⟨r,hr,hu⟩ := centered_dominates hK hP hdiv hL ha
    rw [he]
    exact hu.trans (Finset.le_sup (f := fun r => half L K (L/2-r)) (mem_range.mpr hr))
  · apply Finset.sup_le
    intro r _
    have he := degree_half L K (L/2-r) hK (by omega)
    rw [←he]
    exact Finset.le_sup (f := degree L K) (mem_range.mpr (by omega : L/2-r < L+1))

/-- The maximum incidence increases by a constant after each period. -/
theorem peak_shift {L K P : ℕ} (hK : 2≤K) (hP : 0<P)
    (hdiv : ∀ d, 0<d → d≤K → d∣P) (hL : (K+1)*(2*P+1) ≤ L/2) :
    peak (L+2*P) K = peak L K + jump K P := by
  rw [peak_eq_center hK hP hdiv (by omega : (K+1)*(2*P+1) ≤ (L+2*P)/2),
      peak_eq_center hK hP hdiv hL]
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [centered_shift hK (mem_range.mp hi) hdiv hL]
    exact Nat.add_le_add_right (Finset.le_sup (f := fun r => half L K (L/2-r)) hi) _
  · have hne : (range P).Nonempty := ⟨0,mem_range.mpr hP⟩
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup _ hne (fun r => half L K (L/2-r))
    rw [he,←centered_shift hK (mem_range.mp hi) hdiv hL]
    exact Finset.le_sup (f := fun r => half (L+2*P) K ((L+2*P)/2-r)) hi

/-- Ahmed–Dybizbański–Snevily Conjecture 1, in the additive-periodic
sense illustrated by their table. The statement supplies an explicit threshold. -/
theorem eventual_shift {K : ℕ} (hK : 2≤K) :
    ∃ T C L₀ : ℕ, 0<T ∧ 0<C ∧ ∀ L, L₀≤L → peak (L+T) K = peak L K+C := by
  have hk : 0<K := by omega
  have hfact : K≤K.factorial := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial hk le_rfl)
  have hquot : 1≤K.factorial/K := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hfact)
  have hzero : 0∈range ((K+1)/2) := mem_range.mpr (by omega)
  have hl := Finset.single_le_sum (f := fun j => 2*(K.factorial/(K-j)))
      (fun _ _ => Nat.zero_le _) hzero
  have hjump : 0<jump K K.factorial := by
    simp only [Nat.sub_zero] at hl
    unfold jump
    omega
  refine ⟨2*K.factorial,jump K K.factorial,2*((K+1)*(2*K.factorial+1)),by positivity,hjump,?_⟩
  intro L hL
  exact peak_shift hK (Nat.factorial_pos _) (fun _ hd hk => Nat.dvd_factorial hd hk) (by omega)


/-- On intervals of at least 251 points the five-term maximum degree
increases by twenty on adding twenty-four points. -/
theorem five_term_period {L : ℕ} (hL : 250≤L) : peak (L+24) 4 = peak L 4 + 20 := by
  have hd : ∀ d : ℕ, 0<d → d≤4 → d∣12 := by
    intro d hl hh
    interval_cases d <;> decide
  have hj : jump 4 12 = 20 := by decide
  rw [←hj]
  exact peak_shift (K := 4) (P := 12) (by decide) (by decide) hd (by omega)



/-- A specialization allowing the small initial range to be checked directly.
All five slots are evaluated, including both end positions of a progression. -/
def fiveAt (L x : ℕ) : ℕ :=
  let y := L-x
  y/4 + min x (y/3) + min (x/2) (y/2) + min (x/3) y + x/4

theorem fiveAt_eq (L x : ℕ) : fiveAt L x = degree L 4 x := by
  simp [fiveAt,degree,slot,Finset.sum_range_succ]

def belowAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && belowAll f n

theorem of_belowAll {f : ℕ → Bool} {n : ℕ} (h : belowAll f n = true) :
    ∀ x < n, f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [belowAll,Bool.and_eq_true] at h
    intro x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx|rfl
    · exact ih h.2 _ hx
    · exact h.1

theorem five_cert (L v w : ℕ) (hw : w ≤ L) (hv : fiveAt L w = v)
    (hu : belowAll (fun x => decide (fiveAt L x ≤ v)) (L+1) = true) : peak L 4 = v := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [←fiveAt_eq]
    exact of_decide_eq_true (of_belowAll hu i (mem_range.mp hi))
  · rw [←hv,fiveAt_eq]
    exact Finset.le_sup (f := degree L 4) (mem_range.mpr (by omega : w<L+1))

private theorem value0 : peak 0 4 = 0 := five_cert 0 0 0 (by decide) (by decide) (by decide +kernel)
private theorem value1 : peak 1 4 = 0 := five_cert 1 0 1 (by decide) (by decide) (by decide +kernel)
private theorem value2 : peak 2 4 = 0 := five_cert 2 0 2 (by decide) (by decide) (by decide +kernel)
private theorem value3 : peak 3 4 = 0 := five_cert 3 0 3 (by decide) (by decide) (by decide +kernel)
private theorem value4 : peak 4 4 = 1 := five_cert 4 1 4 (by decide) (by decide) (by decide +kernel)
private theorem value5 : peak 5 4 = 2 := five_cert 5 2 4 (by decide) (by decide) (by decide +kernel)
private theorem value6 : peak 6 4 = 3 := five_cert 6 3 4 (by decide) (by decide) (by decide +kernel)
private theorem value7 : peak 7 4 = 4 := five_cert 7 4 4 (by decide) (by decide) (by decide +kernel)
private theorem value8 : peak 8 4 = 6 := five_cert 8 6 4 (by decide) (by decide) (by decide +kernel)
private theorem value9 : peak 9 4 = 6 := five_cert 9 6 5 (by decide) (by decide) (by decide +kernel)
private theorem value10 : peak 10 4 = 7 := five_cert 10 7 6 (by decide) (by decide) (by decide +kernel)
private theorem value11 : peak 11 4 = 7 := five_cert 11 7 7 (by decide) (by decide) (by decide +kernel)
private theorem value12 : peak 12 4 = 9 := five_cert 12 9 6 (by decide) (by decide) (by decide +kernel)
private theorem value13 : peak 13 4 = 9 := five_cert 13 9 9 (by decide) (by decide) (by decide +kernel)
private theorem value14 : peak 14 4 = 10 := five_cert 14 10 8 (by decide) (by decide) (by decide +kernel)
private theorem value15 : peak 15 4 = 11 := five_cert 15 11 9 (by decide) (by decide) (by decide +kernel)
private theorem value16 : peak 16 4 = 12 := five_cert 16 12 8 (by decide) (by decide) (by decide +kernel)
private theorem value17 : peak 17 4 = 13 := five_cert 17 13 9 (by decide) (by decide) (by decide +kernel)
private theorem value18 : peak 18 4 = 14 := five_cert 18 14 9 (by decide) (by decide) (by decide +kernel)
private theorem value19 : peak 19 4 = 14 := five_cert 19 14 10 (by decide) (by decide) (by decide +kernel)
private theorem value20 : peak 20 4 = 15 := five_cert 20 15 12 (by decide) (by decide) (by decide +kernel)
private theorem value21 : peak 21 4 = 16 := five_cert 21 16 12 (by decide) (by decide) (by decide +kernel)
private theorem value22 : peak 22 4 = 17 := five_cert 22 17 12 (by decide) (by decide) (by decide +kernel)
private theorem value23 : peak 23 4 = 17 := five_cert 23 17 13 (by decide) (by decide) (by decide +kernel)
private theorem value24 : peak 24 4 = 20 := five_cert 24 20 12 (by decide) (by decide) (by decide +kernel)
private theorem value25 : peak 25 4 = 20 := five_cert 25 20 13 (by decide) (by decide) (by decide +kernel)
private theorem value26 : peak 26 4 = 20 := five_cert 26 20 14 (by decide) (by decide) (by decide +kernel)
private theorem value27 : peak 27 4 = 21 := five_cert 27 21 15 (by decide) (by decide) (by decide +kernel)
private theorem value28 : peak 28 4 = 22 := five_cert 28 22 16 (by decide) (by decide) (by decide +kernel)
private theorem value29 : peak 29 4 = 22 := five_cert 29 22 17 (by decide) (by decide) (by decide +kernel)
private theorem value30 : peak 30 4 = 23 := five_cert 30 23 18 (by decide) (by decide) (by decide +kernel)
private theorem value31 : peak 31 4 = 24 := five_cert 31 24 16 (by decide) (by decide) (by decide +kernel)
private theorem value32 : peak 32 4 = 26 := five_cert 32 26 16 (by decide) (by decide) (by decide +kernel)
private theorem value33 : peak 33 4 = 26 := five_cert 33 26 17 (by decide) (by decide) (by decide +kernel)
private theorem value34 : peak 34 4 = 27 := five_cert 34 27 18 (by decide) (by decide) (by decide +kernel)
private theorem value35 : peak 35 4 = 27 := five_cert 35 27 19 (by decide) (by decide) (by decide +kernel)
private theorem value36 : peak 36 4 = 29 := five_cert 36 29 18 (by decide) (by decide) (by decide +kernel)
private theorem value37 : peak 37 4 = 29 := five_cert 37 29 21 (by decide) (by decide) (by decide +kernel)
private theorem value38 : peak 38 4 = 30 := five_cert 38 30 20 (by decide) (by decide) (by decide +kernel)
private theorem value39 : peak 39 4 = 31 := five_cert 39 31 21 (by decide) (by decide) (by decide +kernel)
private theorem value40 : peak 40 4 = 32 := five_cert 40 32 20 (by decide) (by decide) (by decide +kernel)
private theorem value41 : peak 41 4 = 33 := five_cert 41 33 21 (by decide) (by decide) (by decide +kernel)
private theorem value42 : peak 42 4 = 34 := five_cert 42 34 21 (by decide) (by decide) (by decide +kernel)
private theorem value43 : peak 43 4 = 34 := five_cert 43 34 22 (by decide) (by decide) (by decide +kernel)
private theorem value44 : peak 44 4 = 35 := five_cert 44 35 24 (by decide) (by decide) (by decide +kernel)
private theorem value45 : peak 45 4 = 36 := five_cert 45 36 24 (by decide) (by decide) (by decide +kernel)
private theorem value46 : peak 46 4 = 37 := five_cert 46 37 24 (by decide) (by decide) (by decide +kernel)
private theorem value47 : peak 47 4 = 37 := five_cert 47 37 25 (by decide) (by decide) (by decide +kernel)
private theorem value48 : peak 48 4 = 40 := five_cert 48 40 24 (by decide) (by decide) (by decide +kernel)
private theorem value49 : peak 49 4 = 40 := five_cert 49 40 25 (by decide) (by decide) (by decide +kernel)
private theorem value50 : peak 50 4 = 40 := five_cert 50 40 26 (by decide) (by decide) (by decide +kernel)
private theorem value51 : peak 51 4 = 41 := five_cert 51 41 27 (by decide) (by decide) (by decide +kernel)
private theorem value52 : peak 52 4 = 42 := five_cert 52 42 28 (by decide) (by decide) (by decide +kernel)
private theorem value53 : peak 53 4 = 42 := five_cert 53 42 29 (by decide) (by decide) (by decide +kernel)
private theorem value54 : peak 54 4 = 43 := five_cert 54 43 30 (by decide) (by decide) (by decide +kernel)
private theorem value55 : peak 55 4 = 44 := five_cert 55 44 28 (by decide) (by decide) (by decide +kernel)
private theorem value56 : peak 56 4 = 46 := five_cert 56 46 28 (by decide) (by decide) (by decide +kernel)
private theorem value57 : peak 57 4 = 46 := five_cert 57 46 29 (by decide) (by decide) (by decide +kernel)
private theorem value58 : peak 58 4 = 47 := five_cert 58 47 30 (by decide) (by decide) (by decide +kernel)
private theorem value59 : peak 59 4 = 47 := five_cert 59 47 31 (by decide) (by decide) (by decide +kernel)
private theorem value60 : peak 60 4 = 49 := five_cert 60 49 30 (by decide) (by decide) (by decide +kernel)
private theorem value61 : peak 61 4 = 49 := five_cert 61 49 33 (by decide) (by decide) (by decide +kernel)
private theorem value62 : peak 62 4 = 50 := five_cert 62 50 32 (by decide) (by decide) (by decide +kernel)
private theorem value63 : peak 63 4 = 51 := five_cert 63 51 33 (by decide) (by decide) (by decide +kernel)
private theorem value64 : peak 64 4 = 52 := five_cert 64 52 32 (by decide) (by decide) (by decide +kernel)
private theorem value65 : peak 65 4 = 53 := five_cert 65 53 33 (by decide) (by decide) (by decide +kernel)
private theorem value66 : peak 66 4 = 54 := five_cert 66 54 33 (by decide) (by decide) (by decide +kernel)
private theorem value67 : peak 67 4 = 54 := five_cert 67 54 34 (by decide) (by decide) (by decide +kernel)
private theorem value68 : peak 68 4 = 55 := five_cert 68 55 36 (by decide) (by decide) (by decide +kernel)
private theorem value69 : peak 69 4 = 56 := five_cert 69 56 36 (by decide) (by decide) (by decide +kernel)
private theorem value70 : peak 70 4 = 57 := five_cert 70 57 36 (by decide) (by decide) (by decide +kernel)
private theorem value71 : peak 71 4 = 57 := five_cert 71 57 37 (by decide) (by decide) (by decide +kernel)
private theorem value72 : peak 72 4 = 60 := five_cert 72 60 36 (by decide) (by decide) (by decide +kernel)
private theorem value73 : peak 73 4 = 60 := five_cert 73 60 37 (by decide) (by decide) (by decide +kernel)
private theorem value74 : peak 74 4 = 60 := five_cert 74 60 38 (by decide) (by decide) (by decide +kernel)
private theorem value75 : peak 75 4 = 61 := five_cert 75 61 39 (by decide) (by decide) (by decide +kernel)
private theorem value76 : peak 76 4 = 62 := five_cert 76 62 40 (by decide) (by decide) (by decide +kernel)
private theorem value77 : peak 77 4 = 62 := five_cert 77 62 41 (by decide) (by decide) (by decide +kernel)
private theorem value78 : peak 78 4 = 63 := five_cert 78 63 42 (by decide) (by decide) (by decide +kernel)
private theorem value79 : peak 79 4 = 64 := five_cert 79 64 40 (by decide) (by decide) (by decide +kernel)
private theorem value80 : peak 80 4 = 66 := five_cert 80 66 40 (by decide) (by decide) (by decide +kernel)
private theorem value81 : peak 81 4 = 66 := five_cert 81 66 41 (by decide) (by decide) (by decide +kernel)
private theorem value82 : peak 82 4 = 67 := five_cert 82 67 42 (by decide) (by decide) (by decide +kernel)
private theorem value83 : peak 83 4 = 67 := five_cert 83 67 43 (by decide) (by decide) (by decide +kernel)
private theorem value84 : peak 84 4 = 69 := five_cert 84 69 42 (by decide) (by decide) (by decide +kernel)
private theorem value85 : peak 85 4 = 69 := five_cert 85 69 45 (by decide) (by decide) (by decide +kernel)
private theorem value86 : peak 86 4 = 70 := five_cert 86 70 44 (by decide) (by decide) (by decide +kernel)
private theorem value87 : peak 87 4 = 71 := five_cert 87 71 45 (by decide) (by decide) (by decide +kernel)
private theorem value88 : peak 88 4 = 72 := five_cert 88 72 44 (by decide) (by decide) (by decide +kernel)
private theorem value89 : peak 89 4 = 73 := five_cert 89 73 45 (by decide) (by decide) (by decide +kernel)
private theorem value90 : peak 90 4 = 74 := five_cert 90 74 45 (by decide) (by decide) (by decide +kernel)
private theorem value91 : peak 91 4 = 74 := five_cert 91 74 46 (by decide) (by decide) (by decide +kernel)
private theorem value92 : peak 92 4 = 75 := five_cert 92 75 48 (by decide) (by decide) (by decide +kernel)
private theorem value93 : peak 93 4 = 76 := five_cert 93 76 48 (by decide) (by decide) (by decide +kernel)
private theorem value94 : peak 94 4 = 77 := five_cert 94 77 48 (by decide) (by decide) (by decide +kernel)
private theorem value95 : peak 95 4 = 77 := five_cert 95 77 49 (by decide) (by decide) (by decide +kernel)
private theorem value96 : peak 96 4 = 80 := five_cert 96 80 48 (by decide) (by decide) (by decide +kernel)
private theorem value97 : peak 97 4 = 80 := five_cert 97 80 49 (by decide) (by decide) (by decide +kernel)
private theorem value98 : peak 98 4 = 80 := five_cert 98 80 50 (by decide) (by decide) (by decide +kernel)
private theorem value99 : peak 99 4 = 81 := five_cert 99 81 51 (by decide) (by decide) (by decide +kernel)
private theorem value100 : peak 100 4 = 82 := five_cert 100 82 52 (by decide) (by decide) (by decide +kernel)
private theorem value101 : peak 101 4 = 82 := five_cert 101 82 53 (by decide) (by decide) (by decide +kernel)
private theorem value102 : peak 102 4 = 83 := five_cert 102 83 54 (by decide) (by decide) (by decide +kernel)
private theorem value103 : peak 103 4 = 84 := five_cert 103 84 52 (by decide) (by decide) (by decide +kernel)
private theorem value104 : peak 104 4 = 86 := five_cert 104 86 52 (by decide) (by decide) (by decide +kernel)
private theorem value105 : peak 105 4 = 86 := five_cert 105 86 53 (by decide) (by decide) (by decide +kernel)
private theorem value106 : peak 106 4 = 87 := five_cert 106 87 54 (by decide) (by decide) (by decide +kernel)
private theorem value107 : peak 107 4 = 87 := five_cert 107 87 55 (by decide) (by decide) (by decide +kernel)
private theorem value108 : peak 108 4 = 89 := five_cert 108 89 54 (by decide) (by decide) (by decide +kernel)
private theorem value109 : peak 109 4 = 89 := five_cert 109 89 57 (by decide) (by decide) (by decide +kernel)
private theorem value110 : peak 110 4 = 90 := five_cert 110 90 56 (by decide) (by decide) (by decide +kernel)
private theorem value111 : peak 111 4 = 91 := five_cert 111 91 57 (by decide) (by decide) (by decide +kernel)
private theorem value112 : peak 112 4 = 92 := five_cert 112 92 56 (by decide) (by decide) (by decide +kernel)
private theorem value113 : peak 113 4 = 93 := five_cert 113 93 57 (by decide) (by decide) (by decide +kernel)
private theorem value114 : peak 114 4 = 94 := five_cert 114 94 57 (by decide) (by decide) (by decide +kernel)
private theorem value115 : peak 115 4 = 94 := five_cert 115 94 58 (by decide) (by decide) (by decide +kernel)
private theorem value116 : peak 116 4 = 95 := five_cert 116 95 60 (by decide) (by decide) (by decide +kernel)
private theorem value117 : peak 117 4 = 96 := five_cert 117 96 60 (by decide) (by decide) (by decide +kernel)
private theorem value118 : peak 118 4 = 97 := five_cert 118 97 60 (by decide) (by decide) (by decide +kernel)
private theorem value119 : peak 119 4 = 97 := five_cert 119 97 61 (by decide) (by decide) (by decide +kernel)
private theorem value120 : peak 120 4 = 100 := five_cert 120 100 60 (by decide) (by decide) (by decide +kernel)
private theorem value121 : peak 121 4 = 100 := five_cert 121 100 61 (by decide) (by decide) (by decide +kernel)
private theorem value122 : peak 122 4 = 100 := five_cert 122 100 62 (by decide) (by decide) (by decide +kernel)
private theorem value123 : peak 123 4 = 101 := five_cert 123 101 63 (by decide) (by decide) (by decide +kernel)
private theorem value124 : peak 124 4 = 102 := five_cert 124 102 64 (by decide) (by decide) (by decide +kernel)
private theorem value125 : peak 125 4 = 102 := five_cert 125 102 65 (by decide) (by decide) (by decide +kernel)
private theorem value126 : peak 126 4 = 103 := five_cert 126 103 66 (by decide) (by decide) (by decide +kernel)
private theorem value127 : peak 127 4 = 104 := five_cert 127 104 64 (by decide) (by decide) (by decide +kernel)
private theorem value128 : peak 128 4 = 106 := five_cert 128 106 64 (by decide) (by decide) (by decide +kernel)
private theorem value129 : peak 129 4 = 106 := five_cert 129 106 65 (by decide) (by decide) (by decide +kernel)
private theorem value130 : peak 130 4 = 107 := five_cert 130 107 66 (by decide) (by decide) (by decide +kernel)
private theorem value131 : peak 131 4 = 107 := five_cert 131 107 67 (by decide) (by decide) (by decide +kernel)
private theorem value132 : peak 132 4 = 109 := five_cert 132 109 66 (by decide) (by decide) (by decide +kernel)
private theorem value133 : peak 133 4 = 109 := five_cert 133 109 69 (by decide) (by decide) (by decide +kernel)
private theorem value134 : peak 134 4 = 110 := five_cert 134 110 68 (by decide) (by decide) (by decide +kernel)
private theorem value135 : peak 135 4 = 111 := five_cert 135 111 69 (by decide) (by decide) (by decide +kernel)
private theorem value136 : peak 136 4 = 112 := five_cert 136 112 68 (by decide) (by decide) (by decide +kernel)
private theorem value137 : peak 137 4 = 113 := five_cert 137 113 69 (by decide) (by decide) (by decide +kernel)
private theorem value138 : peak 138 4 = 114 := five_cert 138 114 69 (by decide) (by decide) (by decide +kernel)
private theorem value139 : peak 139 4 = 114 := five_cert 139 114 70 (by decide) (by decide) (by decide +kernel)
private theorem value140 : peak 140 4 = 115 := five_cert 140 115 72 (by decide) (by decide) (by decide +kernel)
private theorem value141 : peak 141 4 = 116 := five_cert 141 116 72 (by decide) (by decide) (by decide +kernel)
private theorem value142 : peak 142 4 = 117 := five_cert 142 117 72 (by decide) (by decide) (by decide +kernel)
private theorem value143 : peak 143 4 = 117 := five_cert 143 117 73 (by decide) (by decide) (by decide +kernel)
private theorem value144 : peak 144 4 = 120 := five_cert 144 120 72 (by decide) (by decide) (by decide +kernel)
private theorem value145 : peak 145 4 = 120 := five_cert 145 120 73 (by decide) (by decide) (by decide +kernel)
private theorem value146 : peak 146 4 = 120 := five_cert 146 120 74 (by decide) (by decide) (by decide +kernel)
private theorem value147 : peak 147 4 = 121 := five_cert 147 121 75 (by decide) (by decide) (by decide +kernel)
private theorem value148 : peak 148 4 = 122 := five_cert 148 122 76 (by decide) (by decide) (by decide +kernel)
private theorem value149 : peak 149 4 = 122 := five_cert 149 122 77 (by decide) (by decide) (by decide +kernel)
private theorem value150 : peak 150 4 = 123 := five_cert 150 123 78 (by decide) (by decide) (by decide +kernel)
private theorem value151 : peak 151 4 = 124 := five_cert 151 124 76 (by decide) (by decide) (by decide +kernel)
private theorem value152 : peak 152 4 = 126 := five_cert 152 126 76 (by decide) (by decide) (by decide +kernel)
private theorem value153 : peak 153 4 = 126 := five_cert 153 126 77 (by decide) (by decide) (by decide +kernel)
private theorem value154 : peak 154 4 = 127 := five_cert 154 127 78 (by decide) (by decide) (by decide +kernel)
private theorem value155 : peak 155 4 = 127 := five_cert 155 127 79 (by decide) (by decide) (by decide +kernel)
private theorem value156 : peak 156 4 = 129 := five_cert 156 129 78 (by decide) (by decide) (by decide +kernel)
private theorem value157 : peak 157 4 = 129 := five_cert 157 129 81 (by decide) (by decide) (by decide +kernel)
private theorem value158 : peak 158 4 = 130 := five_cert 158 130 80 (by decide) (by decide) (by decide +kernel)
private theorem value159 : peak 159 4 = 131 := five_cert 159 131 81 (by decide) (by decide) (by decide +kernel)
private theorem value160 : peak 160 4 = 132 := five_cert 160 132 80 (by decide) (by decide) (by decide +kernel)
private theorem value161 : peak 161 4 = 133 := five_cert 161 133 81 (by decide) (by decide) (by decide +kernel)
private theorem value162 : peak 162 4 = 134 := five_cert 162 134 81 (by decide) (by decide) (by decide +kernel)
private theorem value163 : peak 163 4 = 134 := five_cert 163 134 82 (by decide) (by decide) (by decide +kernel)
private theorem value164 : peak 164 4 = 135 := five_cert 164 135 84 (by decide) (by decide) (by decide +kernel)
private theorem value165 : peak 165 4 = 136 := five_cert 165 136 84 (by decide) (by decide) (by decide +kernel)
private theorem value166 : peak 166 4 = 137 := five_cert 166 137 84 (by decide) (by decide) (by decide +kernel)
private theorem value167 : peak 167 4 = 137 := five_cert 167 137 85 (by decide) (by decide) (by decide +kernel)
private theorem value168 : peak 168 4 = 140 := five_cert 168 140 84 (by decide) (by decide) (by decide +kernel)
private theorem value169 : peak 169 4 = 140 := five_cert 169 140 85 (by decide) (by decide) (by decide +kernel)
private theorem value170 : peak 170 4 = 140 := five_cert 170 140 86 (by decide) (by decide) (by decide +kernel)
private theorem value171 : peak 171 4 = 141 := five_cert 171 141 87 (by decide) (by decide) (by decide +kernel)
private theorem value172 : peak 172 4 = 142 := five_cert 172 142 88 (by decide) (by decide) (by decide +kernel)
private theorem value173 : peak 173 4 = 142 := five_cert 173 142 89 (by decide) (by decide) (by decide +kernel)
private theorem value174 : peak 174 4 = 143 := five_cert 174 143 90 (by decide) (by decide) (by decide +kernel)
private theorem value175 : peak 175 4 = 144 := five_cert 175 144 88 (by decide) (by decide) (by decide +kernel)
private theorem value176 : peak 176 4 = 146 := five_cert 176 146 88 (by decide) (by decide) (by decide +kernel)
private theorem value177 : peak 177 4 = 146 := five_cert 177 146 89 (by decide) (by decide) (by decide +kernel)
private theorem value178 : peak 178 4 = 147 := five_cert 178 147 90 (by decide) (by decide) (by decide +kernel)
private theorem value179 : peak 179 4 = 147 := five_cert 179 147 91 (by decide) (by decide) (by decide +kernel)
private theorem value180 : peak 180 4 = 149 := five_cert 180 149 90 (by decide) (by decide) (by decide +kernel)
private theorem value181 : peak 181 4 = 149 := five_cert 181 149 93 (by decide) (by decide) (by decide +kernel)
private theorem value182 : peak 182 4 = 150 := five_cert 182 150 92 (by decide) (by decide) (by decide +kernel)
private theorem value183 : peak 183 4 = 151 := five_cert 183 151 93 (by decide) (by decide) (by decide +kernel)
private theorem value184 : peak 184 4 = 152 := five_cert 184 152 92 (by decide) (by decide) (by decide +kernel)
private theorem value185 : peak 185 4 = 153 := five_cert 185 153 93 (by decide) (by decide) (by decide +kernel)
private theorem value186 : peak 186 4 = 154 := five_cert 186 154 93 (by decide) (by decide) (by decide +kernel)
private theorem value187 : peak 187 4 = 154 := five_cert 187 154 94 (by decide) (by decide) (by decide +kernel)
private theorem value188 : peak 188 4 = 155 := five_cert 188 155 96 (by decide) (by decide) (by decide +kernel)
private theorem value189 : peak 189 4 = 156 := five_cert 189 156 96 (by decide) (by decide) (by decide +kernel)
private theorem value190 : peak 190 4 = 157 := five_cert 190 157 96 (by decide) (by decide) (by decide +kernel)
private theorem value191 : peak 191 4 = 157 := five_cert 191 157 97 (by decide) (by decide) (by decide +kernel)
private theorem value192 : peak 192 4 = 160 := five_cert 192 160 96 (by decide) (by decide) (by decide +kernel)
private theorem value193 : peak 193 4 = 160 := five_cert 193 160 97 (by decide) (by decide) (by decide +kernel)
private theorem value194 : peak 194 4 = 160 := five_cert 194 160 98 (by decide) (by decide) (by decide +kernel)
private theorem value195 : peak 195 4 = 161 := five_cert 195 161 99 (by decide) (by decide) (by decide +kernel)
private theorem value196 : peak 196 4 = 162 := five_cert 196 162 100 (by decide) (by decide) (by decide +kernel)
private theorem value197 : peak 197 4 = 162 := five_cert 197 162 101 (by decide) (by decide) (by decide +kernel)
private theorem value198 : peak 198 4 = 163 := five_cert 198 163 102 (by decide) (by decide) (by decide +kernel)
private theorem value199 : peak 199 4 = 164 := five_cert 199 164 100 (by decide) (by decide) (by decide +kernel)
private theorem value200 : peak 200 4 = 166 := five_cert 200 166 100 (by decide) (by decide) (by decide +kernel)
private theorem value201 : peak 201 4 = 166 := five_cert 201 166 101 (by decide) (by decide) (by decide +kernel)
private theorem value202 : peak 202 4 = 167 := five_cert 202 167 102 (by decide) (by decide) (by decide +kernel)
private theorem value203 : peak 203 4 = 167 := five_cert 203 167 103 (by decide) (by decide) (by decide +kernel)
private theorem value204 : peak 204 4 = 169 := five_cert 204 169 102 (by decide) (by decide) (by decide +kernel)
private theorem value205 : peak 205 4 = 169 := five_cert 205 169 105 (by decide) (by decide) (by decide +kernel)
private theorem value206 : peak 206 4 = 170 := five_cert 206 170 104 (by decide) (by decide) (by decide +kernel)
private theorem value207 : peak 207 4 = 171 := five_cert 207 171 105 (by decide) (by decide) (by decide +kernel)
private theorem value208 : peak 208 4 = 172 := five_cert 208 172 104 (by decide) (by decide) (by decide +kernel)
private theorem value209 : peak 209 4 = 173 := five_cert 209 173 105 (by decide) (by decide) (by decide +kernel)
private theorem value210 : peak 210 4 = 174 := five_cert 210 174 105 (by decide) (by decide) (by decide +kernel)
private theorem value211 : peak 211 4 = 174 := five_cert 211 174 106 (by decide) (by decide) (by decide +kernel)
private theorem value212 : peak 212 4 = 175 := five_cert 212 175 108 (by decide) (by decide) (by decide +kernel)
private theorem value213 : peak 213 4 = 176 := five_cert 213 176 108 (by decide) (by decide) (by decide +kernel)
private theorem value214 : peak 214 4 = 177 := five_cert 214 177 108 (by decide) (by decide) (by decide +kernel)
private theorem value215 : peak 215 4 = 177 := five_cert 215 177 109 (by decide) (by decide) (by decide +kernel)
private theorem value216 : peak 216 4 = 180 := five_cert 216 180 108 (by decide) (by decide) (by decide +kernel)
private theorem value217 : peak 217 4 = 180 := five_cert 217 180 109 (by decide) (by decide) (by decide +kernel)
private theorem value218 : peak 218 4 = 180 := five_cert 218 180 110 (by decide) (by decide) (by decide +kernel)
private theorem value219 : peak 219 4 = 181 := five_cert 219 181 111 (by decide) (by decide) (by decide +kernel)
private theorem value220 : peak 220 4 = 182 := five_cert 220 182 112 (by decide) (by decide) (by decide +kernel)
private theorem value221 : peak 221 4 = 182 := five_cert 221 182 113 (by decide) (by decide) (by decide +kernel)
private theorem value222 : peak 222 4 = 183 := five_cert 222 183 114 (by decide) (by decide) (by decide +kernel)
private theorem value223 : peak 223 4 = 184 := five_cert 223 184 112 (by decide) (by decide) (by decide +kernel)
private theorem value224 : peak 224 4 = 186 := five_cert 224 186 112 (by decide) (by decide) (by decide +kernel)
private theorem value225 : peak 225 4 = 186 := five_cert 225 186 113 (by decide) (by decide) (by decide +kernel)
private theorem value226 : peak 226 4 = 187 := five_cert 226 187 114 (by decide) (by decide) (by decide +kernel)
private theorem value227 : peak 227 4 = 187 := five_cert 227 187 115 (by decide) (by decide) (by decide +kernel)
private theorem value228 : peak 228 4 = 189 := five_cert 228 189 114 (by decide) (by decide) (by decide +kernel)
private theorem value229 : peak 229 4 = 189 := five_cert 229 189 117 (by decide) (by decide) (by decide +kernel)
private theorem value230 : peak 230 4 = 190 := five_cert 230 190 116 (by decide) (by decide) (by decide +kernel)
private theorem value231 : peak 231 4 = 191 := five_cert 231 191 117 (by decide) (by decide) (by decide +kernel)
private theorem value232 : peak 232 4 = 192 := five_cert 232 192 116 (by decide) (by decide) (by decide +kernel)
private theorem value233 : peak 233 4 = 193 := five_cert 233 193 117 (by decide) (by decide) (by decide +kernel)
private theorem value234 : peak 234 4 = 194 := five_cert 234 194 117 (by decide) (by decide) (by decide +kernel)
private theorem value235 : peak 235 4 = 194 := five_cert 235 194 118 (by decide) (by decide) (by decide +kernel)
private theorem value236 : peak 236 4 = 195 := five_cert 236 195 120 (by decide) (by decide) (by decide +kernel)
private theorem value237 : peak 237 4 = 196 := five_cert 237 196 120 (by decide) (by decide) (by decide +kernel)
private theorem value238 : peak 238 4 = 197 := five_cert 238 197 120 (by decide) (by decide) (by decide +kernel)
private theorem value239 : peak 239 4 = 197 := five_cert 239 197 121 (by decide) (by decide) (by decide +kernel)
private theorem value240 : peak 240 4 = 200 := five_cert 240 200 120 (by decide) (by decide) (by decide +kernel)
private theorem value241 : peak 241 4 = 200 := five_cert 241 200 121 (by decide) (by decide) (by decide +kernel)
private theorem value242 : peak 242 4 = 200 := five_cert 242 200 122 (by decide) (by decide) (by decide +kernel)
private theorem value243 : peak 243 4 = 201 := five_cert 243 201 123 (by decide) (by decide) (by decide +kernel)
private theorem value244 : peak 244 4 = 202 := five_cert 244 202 124 (by decide) (by decide) (by decide +kernel)
private theorem value245 : peak 245 4 = 202 := five_cert 245 202 125 (by decide) (by decide) (by decide +kernel)
private theorem value246 : peak 246 4 = 203 := five_cert 246 203 126 (by decide) (by decide) (by decide +kernel)
private theorem value247 : peak 247 4 = 204 := five_cert 247 204 124 (by decide) (by decide) (by decide +kernel)
private theorem value248 : peak 248 4 = 206 := five_cert 248 206 124 (by decide) (by decide) (by decide +kernel)
private theorem value249 : peak 249 4 = 206 := five_cert 249 206 125 (by decide) (by decide) (by decide +kernel)
private theorem value250 : peak 250 4 = 207 := five_cert 250 207 126 (by decide) (by decide) (by decide +kernel)
private theorem value251 : peak 251 4 = 207 := five_cert 251 207 127 (by decide) (by decide) (by decide +kernel)
private theorem value252 : peak 252 4 = 209 := five_cert 252 209 126 (by decide) (by decide) (by decide +kernel)
private theorem value253 : peak 253 4 = 209 := five_cert 253 209 129 (by decide) (by decide) (by decide +kernel)
private theorem value254 : peak 254 4 = 210 := five_cert 254 210 128 (by decide) (by decide) (by decide +kernel)
private theorem value255 : peak 255 4 = 211 := five_cert 255 211 129 (by decide) (by decide) (by decide +kernel)
private theorem value256 : peak 256 4 = 212 := five_cert 256 212 128 (by decide) (by decide) (by decide +kernel)
private theorem value257 : peak 257 4 = 213 := five_cert 257 213 129 (by decide) (by decide) (by decide +kernel)
private theorem value258 : peak 258 4 = 214 := five_cert 258 214 129 (by decide) (by decide) (by decide +kernel)
private theorem value259 : peak 259 4 = 214 := five_cert 259 214 130 (by decide) (by decide) (by decide +kernel)
private theorem value260 : peak 260 4 = 215 := five_cert 260 215 132 (by decide) (by decide) (by decide +kernel)
private theorem value261 : peak 261 4 = 216 := five_cert 261 216 132 (by decide) (by decide) (by decide +kernel)
private theorem value262 : peak 262 4 = 217 := five_cert 262 217 132 (by decide) (by decide) (by decide +kernel)
private theorem value263 : peak 263 4 = 217 := five_cert 263 217 133 (by decide) (by decide) (by decide +kernel)
private theorem value264 : peak 264 4 = 220 := five_cert 264 220 132 (by decide) (by decide) (by decide +kernel)
private theorem value265 : peak 265 4 = 220 := five_cert 265 220 133 (by decide) (by decide) (by decide +kernel)
private theorem value266 : peak 266 4 = 220 := five_cert 266 220 134 (by decide) (by decide) (by decide +kernel)
private theorem value267 : peak 267 4 = 221 := five_cert 267 221 135 (by decide) (by decide) (by decide +kernel)
private theorem value268 : peak 268 4 = 222 := five_cert 268 222 136 (by decide) (by decide) (by decide +kernel)
private theorem value269 : peak 269 4 = 222 := five_cert 269 222 137 (by decide) (by decide) (by decide +kernel)
private theorem value270 : peak 270 4 = 223 := five_cert 270 223 138 (by decide) (by decide) (by decide +kernel)
private theorem value271 : peak 271 4 = 224 := five_cert 271 224 136 (by decide) (by decide) (by decide +kernel)
private theorem value272 : peak 272 4 = 226 := five_cert 272 226 136 (by decide) (by decide) (by decide +kernel)
private theorem value273 : peak 273 4 = 226 := five_cert 273 226 137 (by decide) (by decide) (by decide +kernel)

private theorem initial5 (L : ℕ) (ha : 5 ≤ L) (hb : L ≤ 14) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value29,value5]
  · rw [value30,value6]
  · rw [value31,value7]
  · rw [value32,value8]
  · rw [value33,value9]
  · rw [value34,value10]
  · rw [value35,value11]
  · rw [value36,value12]
  · rw [value37,value13]
  · rw [value38,value14]
private theorem initial15 (L : ℕ) (ha : 15 ≤ L) (hb : L ≤ 24) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value39,value15]
  · rw [value40,value16]
  · rw [value41,value17]
  · rw [value42,value18]
  · rw [value43,value19]
  · rw [value44,value20]
  · rw [value45,value21]
  · rw [value46,value22]
  · rw [value47,value23]
  · rw [value48,value24]
private theorem initial25 (L : ℕ) (ha : 25 ≤ L) (hb : L ≤ 34) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value49,value25]
  · rw [value50,value26]
  · rw [value51,value27]
  · rw [value52,value28]
  · rw [value53,value29]
  · rw [value54,value30]
  · rw [value55,value31]
  · rw [value56,value32]
  · rw [value57,value33]
  · rw [value58,value34]
private theorem initial35 (L : ℕ) (ha : 35 ≤ L) (hb : L ≤ 44) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value59,value35]
  · rw [value60,value36]
  · rw [value61,value37]
  · rw [value62,value38]
  · rw [value63,value39]
  · rw [value64,value40]
  · rw [value65,value41]
  · rw [value66,value42]
  · rw [value67,value43]
  · rw [value68,value44]
private theorem initial45 (L : ℕ) (ha : 45 ≤ L) (hb : L ≤ 54) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value69,value45]
  · rw [value70,value46]
  · rw [value71,value47]
  · rw [value72,value48]
  · rw [value73,value49]
  · rw [value74,value50]
  · rw [value75,value51]
  · rw [value76,value52]
  · rw [value77,value53]
  · rw [value78,value54]
private theorem initial55 (L : ℕ) (ha : 55 ≤ L) (hb : L ≤ 64) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value79,value55]
  · rw [value80,value56]
  · rw [value81,value57]
  · rw [value82,value58]
  · rw [value83,value59]
  · rw [value84,value60]
  · rw [value85,value61]
  · rw [value86,value62]
  · rw [value87,value63]
  · rw [value88,value64]
private theorem initial65 (L : ℕ) (ha : 65 ≤ L) (hb : L ≤ 74) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value89,value65]
  · rw [value90,value66]
  · rw [value91,value67]
  · rw [value92,value68]
  · rw [value93,value69]
  · rw [value94,value70]
  · rw [value95,value71]
  · rw [value96,value72]
  · rw [value97,value73]
  · rw [value98,value74]
private theorem initial75 (L : ℕ) (ha : 75 ≤ L) (hb : L ≤ 84) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value99,value75]
  · rw [value100,value76]
  · rw [value101,value77]
  · rw [value102,value78]
  · rw [value103,value79]
  · rw [value104,value80]
  · rw [value105,value81]
  · rw [value106,value82]
  · rw [value107,value83]
  · rw [value108,value84]
private theorem initial85 (L : ℕ) (ha : 85 ≤ L) (hb : L ≤ 94) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value109,value85]
  · rw [value110,value86]
  · rw [value111,value87]
  · rw [value112,value88]
  · rw [value113,value89]
  · rw [value114,value90]
  · rw [value115,value91]
  · rw [value116,value92]
  · rw [value117,value93]
  · rw [value118,value94]
private theorem initial95 (L : ℕ) (ha : 95 ≤ L) (hb : L ≤ 104) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value119,value95]
  · rw [value120,value96]
  · rw [value121,value97]
  · rw [value122,value98]
  · rw [value123,value99]
  · rw [value124,value100]
  · rw [value125,value101]
  · rw [value126,value102]
  · rw [value127,value103]
  · rw [value128,value104]
private theorem initial105 (L : ℕ) (ha : 105 ≤ L) (hb : L ≤ 114) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value129,value105]
  · rw [value130,value106]
  · rw [value131,value107]
  · rw [value132,value108]
  · rw [value133,value109]
  · rw [value134,value110]
  · rw [value135,value111]
  · rw [value136,value112]
  · rw [value137,value113]
  · rw [value138,value114]
private theorem initial115 (L : ℕ) (ha : 115 ≤ L) (hb : L ≤ 124) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value139,value115]
  · rw [value140,value116]
  · rw [value141,value117]
  · rw [value142,value118]
  · rw [value143,value119]
  · rw [value144,value120]
  · rw [value145,value121]
  · rw [value146,value122]
  · rw [value147,value123]
  · rw [value148,value124]
private theorem initial125 (L : ℕ) (ha : 125 ≤ L) (hb : L ≤ 134) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value149,value125]
  · rw [value150,value126]
  · rw [value151,value127]
  · rw [value152,value128]
  · rw [value153,value129]
  · rw [value154,value130]
  · rw [value155,value131]
  · rw [value156,value132]
  · rw [value157,value133]
  · rw [value158,value134]
private theorem initial135 (L : ℕ) (ha : 135 ≤ L) (hb : L ≤ 144) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value159,value135]
  · rw [value160,value136]
  · rw [value161,value137]
  · rw [value162,value138]
  · rw [value163,value139]
  · rw [value164,value140]
  · rw [value165,value141]
  · rw [value166,value142]
  · rw [value167,value143]
  · rw [value168,value144]
private theorem initial145 (L : ℕ) (ha : 145 ≤ L) (hb : L ≤ 154) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value169,value145]
  · rw [value170,value146]
  · rw [value171,value147]
  · rw [value172,value148]
  · rw [value173,value149]
  · rw [value174,value150]
  · rw [value175,value151]
  · rw [value176,value152]
  · rw [value177,value153]
  · rw [value178,value154]
private theorem initial155 (L : ℕ) (ha : 155 ≤ L) (hb : L ≤ 164) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value179,value155]
  · rw [value180,value156]
  · rw [value181,value157]
  · rw [value182,value158]
  · rw [value183,value159]
  · rw [value184,value160]
  · rw [value185,value161]
  · rw [value186,value162]
  · rw [value187,value163]
  · rw [value188,value164]
private theorem initial165 (L : ℕ) (ha : 165 ≤ L) (hb : L ≤ 174) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value189,value165]
  · rw [value190,value166]
  · rw [value191,value167]
  · rw [value192,value168]
  · rw [value193,value169]
  · rw [value194,value170]
  · rw [value195,value171]
  · rw [value196,value172]
  · rw [value197,value173]
  · rw [value198,value174]
private theorem initial175 (L : ℕ) (ha : 175 ≤ L) (hb : L ≤ 184) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value199,value175]
  · rw [value200,value176]
  · rw [value201,value177]
  · rw [value202,value178]
  · rw [value203,value179]
  · rw [value204,value180]
  · rw [value205,value181]
  · rw [value206,value182]
  · rw [value207,value183]
  · rw [value208,value184]
private theorem initial185 (L : ℕ) (ha : 185 ≤ L) (hb : L ≤ 194) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value209,value185]
  · rw [value210,value186]
  · rw [value211,value187]
  · rw [value212,value188]
  · rw [value213,value189]
  · rw [value214,value190]
  · rw [value215,value191]
  · rw [value216,value192]
  · rw [value217,value193]
  · rw [value218,value194]
private theorem initial195 (L : ℕ) (ha : 195 ≤ L) (hb : L ≤ 204) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value219,value195]
  · rw [value220,value196]
  · rw [value221,value197]
  · rw [value222,value198]
  · rw [value223,value199]
  · rw [value224,value200]
  · rw [value225,value201]
  · rw [value226,value202]
  · rw [value227,value203]
  · rw [value228,value204]
private theorem initial205 (L : ℕ) (ha : 205 ≤ L) (hb : L ≤ 214) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value229,value205]
  · rw [value230,value206]
  · rw [value231,value207]
  · rw [value232,value208]
  · rw [value233,value209]
  · rw [value234,value210]
  · rw [value235,value211]
  · rw [value236,value212]
  · rw [value237,value213]
  · rw [value238,value214]
private theorem initial215 (L : ℕ) (ha : 215 ≤ L) (hb : L ≤ 224) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value239,value215]
  · rw [value240,value216]
  · rw [value241,value217]
  · rw [value242,value218]
  · rw [value243,value219]
  · rw [value244,value220]
  · rw [value245,value221]
  · rw [value246,value222]
  · rw [value247,value223]
  · rw [value248,value224]
private theorem initial225 (L : ℕ) (ha : 225 ≤ L) (hb : L ≤ 234) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value249,value225]
  · rw [value250,value226]
  · rw [value251,value227]
  · rw [value252,value228]
  · rw [value253,value229]
  · rw [value254,value230]
  · rw [value255,value231]
  · rw [value256,value232]
  · rw [value257,value233]
  · rw [value258,value234]
private theorem initial235 (L : ℕ) (ha : 235 ≤ L) (hb : L ≤ 244) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value259,value235]
  · rw [value260,value236]
  · rw [value261,value237]
  · rw [value262,value238]
  · rw [value263,value239]
  · rw [value264,value240]
  · rw [value265,value241]
  · rw [value266,value242]
  · rw [value267,value243]
  · rw [value268,value244]
private theorem initial245 (L : ℕ) (ha : 245 ≤ L) (hb : L ≤ 249) :
    peak (L+24) 4 = peak L 4 + 20 := by
  interval_cases L
  · rw [value269,value245]
  · rw [value270,value246]
  · rw [value271,value247]
  · rw [value272,value248]
  · rw [value273,value249]
/-- The eventual five-term period is already valid for every length n ≥ 6.
The preceding length n = 5 is an exception. -/
theorem five_term_period_sharp {L : ℕ} (hL : 5 ≤ L) :
    peak (L+24) 4 = peak L 4 + 20 := by
  by_cases h : 250 ≤ L
  · exact five_term_period h
  by_cases h5 : L ≤ 14
  · exact initial5 L (by omega) h5
  by_cases h15 : L ≤ 24
  · exact initial15 L (by omega) h15
  by_cases h25 : L ≤ 34
  · exact initial25 L (by omega) h25
  by_cases h35 : L ≤ 44
  · exact initial35 L (by omega) h35
  by_cases h45 : L ≤ 54
  · exact initial45 L (by omega) h45
  by_cases h55 : L ≤ 64
  · exact initial55 L (by omega) h55
  by_cases h65 : L ≤ 74
  · exact initial65 L (by omega) h65
  by_cases h75 : L ≤ 84
  · exact initial75 L (by omega) h75
  by_cases h85 : L ≤ 94
  · exact initial85 L (by omega) h85
  by_cases h95 : L ≤ 104
  · exact initial95 L (by omega) h95
  by_cases h105 : L ≤ 114
  · exact initial105 L (by omega) h105
  by_cases h115 : L ≤ 124
  · exact initial115 L (by omega) h115
  by_cases h125 : L ≤ 134
  · exact initial125 L (by omega) h125
  by_cases h135 : L ≤ 144
  · exact initial135 L (by omega) h135
  by_cases h145 : L ≤ 154
  · exact initial145 L (by omega) h145
  by_cases h155 : L ≤ 164
  · exact initial155 L (by omega) h155
  by_cases h165 : L ≤ 174
  · exact initial165 L (by omega) h165
  by_cases h175 : L ≤ 184
  · exact initial175 L (by omega) h175
  by_cases h185 : L ≤ 194
  · exact initial185 L (by omega) h185
  by_cases h195 : L ≤ 204
  · exact initial195 L (by omega) h195
  by_cases h205 : L ≤ 214
  · exact initial205 L (by omega) h205
  by_cases h215 : L ≤ 224
  · exact initial215 L (by omega) h215
  by_cases h225 : L ≤ 234
  · exact initial225 L (by omega) h225
  by_cases h235 : L ≤ 244
  · exact initial235 L (by omega) h235
  by_cases h245 : L ≤ 249
  · exact initial245 L (by omega) h245
  omega

theorem five_term_last_exception : peak (4+24) 4 ≠ peak 4 4 + 20 := by
  rw [value28,value4]
  decide


theorem five_period_iter (L q : ℕ) (hL : 5 ≤ L) :
    peak (L+24*q) 4 = peak L 4 + 20*q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,
        five_term_period_sharp (by omega : 5 ≤ L+24*q),ih]
    omega

private theorem exclude_residue {r C D : ℕ} (hr : 0 < r) (hr' : r < 24)
    (h : ∀ L ≥ 5, peak (L+r) 4+D = peak L 4+C) : False := by
  interval_cases r
  · have h₁ := h 5 (by decide)
    have h₂ := h 7 (by decide)
    change peak 6 4+D = peak 5 4+C at h₁
    change peak 8 4+D = peak 7 4+C at h₂
    rw [value6,value5] at h₁
    rw [value8,value7] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 7 4+D = peak 5 4+C at h₁
    change peak 8 4+D = peak 6 4+C at h₂
    rw [value7,value5] at h₁
    rw [value8,value6] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 8 4+D = peak 5 4+C at h₁
    change peak 9 4+D = peak 6 4+C at h₂
    rw [value8,value5] at h₁
    rw [value9,value6] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 7 (by decide)
    change peak 9 4+D = peak 5 4+C at h₁
    change peak 11 4+D = peak 7 4+C at h₂
    rw [value9,value5] at h₁
    rw [value11,value7] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 10 4+D = peak 5 4+C at h₁
    change peak 11 4+D = peak 6 4+C at h₂
    rw [value10,value5] at h₁
    rw [value11,value6] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 11 4+D = peak 5 4+C at h₁
    change peak 12 4+D = peak 6 4+C at h₂
    rw [value11,value5] at h₁
    rw [value12,value6] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 12 4+D = peak 5 4+C at h₁
    change peak 13 4+D = peak 6 4+C at h₂
    rw [value12,value5] at h₁
    rw [value13,value6] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 8 (by decide)
    change peak 13 4+D = peak 5 4+C at h₁
    change peak 16 4+D = peak 8 4+C at h₂
    rw [value13,value5] at h₁
    rw [value16,value8] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 8 (by decide)
    change peak 14 4+D = peak 5 4+C at h₁
    change peak 17 4+D = peak 8 4+C at h₂
    rw [value14,value5] at h₁
    rw [value17,value8] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 8 (by decide)
    change peak 15 4+D = peak 5 4+C at h₁
    change peak 18 4+D = peak 8 4+C at h₂
    rw [value15,value5] at h₁
    rw [value18,value8] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 8 (by decide)
    change peak 16 4+D = peak 5 4+C at h₁
    change peak 19 4+D = peak 8 4+C at h₂
    rw [value16,value5] at h₁
    rw [value19,value8] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 7 (by decide)
    change peak 17 4+D = peak 5 4+C at h₁
    change peak 19 4+D = peak 7 4+C at h₂
    rw [value17,value5] at h₁
    rw [value19,value7] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 18 4+D = peak 5 4+C at h₁
    change peak 19 4+D = peak 6 4+C at h₂
    rw [value18,value5] at h₁
    rw [value19,value6] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 8 (by decide)
    change peak 19 4+D = peak 5 4+C at h₁
    change peak 22 4+D = peak 8 4+C at h₂
    rw [value19,value5] at h₁
    rw [value22,value8] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 8 (by decide)
    change peak 20 4+D = peak 5 4+C at h₁
    change peak 23 4+D = peak 8 4+C at h₂
    rw [value20,value5] at h₁
    rw [value23,value8] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 7 (by decide)
    change peak 21 4+D = peak 5 4+C at h₁
    change peak 23 4+D = peak 7 4+C at h₂
    rw [value21,value5] at h₁
    rw [value23,value7] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 22 4+D = peak 5 4+C at h₁
    change peak 23 4+D = peak 6 4+C at h₂
    rw [value22,value5] at h₁
    rw [value23,value6] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 23 4+D = peak 5 4+C at h₁
    change peak 24 4+D = peak 6 4+C at h₂
    rw [value23,value5] at h₁
    rw [value24,value6] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 24 4+D = peak 5 4+C at h₁
    change peak 25 4+D = peak 6 4+C at h₂
    rw [value24,value5] at h₁
    rw [value25,value6] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 25 4+D = peak 5 4+C at h₁
    change peak 26 4+D = peak 6 4+C at h₂
    rw [value25,value5] at h₁
    rw [value26,value6] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 8 (by decide)
    change peak 26 4+D = peak 5 4+C at h₁
    change peak 29 4+D = peak 8 4+C at h₂
    rw [value26,value5] at h₁
    rw [value29,value8] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 7 (by decide)
    change peak 27 4+D = peak 5 4+C at h₁
    change peak 29 4+D = peak 7 4+C at h₂
    rw [value27,value5] at h₁
    rw [value29,value7] at h₂
    omega
  · have h₁ := h 5 (by decide)
    have h₂ := h 6 (by decide)
    change peak 28 4+D = peak 5 4+C at h₁
    change peak 29 4+D = peak 6 4+C at h₂
    rw [value28,value5] at h₁
    rw [value29,value6] at h₂
    omega

/-- Every eventual additive period for five-term progressions is an integer
multiple of the period 24, with the corresponding multiple of the jump 20. -/
theorem five_all_periods {T C N : ℕ} (h : ∀ L ≥ N, peak (L+T) 4 = peak L 4+C) :
    ∃ q : ℕ, T=24*q ∧ C=20*q := by
  have early (L : ℕ) (hl : 5 ≤ L) : peak (L+T) 4 = peak L 4+C := by
    have hh := h (L+24*N) (by omega)
    rw [show L+24*N+T = (L+T)+24*N by omega,
        five_period_iter (L+T) N (by omega),five_period_iter L N hl] at hh
    omega
  let r := T%24
  let q := T/24
  have he : r+24*q=T := Nat.mod_add_div T 24
  have fixed (L : ℕ) (hl : 5 ≤ L) :
      peak (L+r) 4+20*q = peak L 4+C := by
    rw [←five_period_iter (L+r) q (by omega),show L+r+24*q=L+T by omega]
    exact early L hl
  have hz : r=0 := by
    by_contra! hn
    exact exclude_residue (by omega) (Nat.mod_lt T (by decide)) fixed
  have hv := fixed 5 (by decide)
  rw [hz,Nat.add_zero] at hv
  exact ⟨q,by omega,by omega⟩

/-- For every even progression length at least four, peak-incidence
multiplicity grows at least linearly with the interval length. The displayed
threshold is linear in m for fixed K and common period P. -/
theorem even_peak_multiplicity {L K P m : ℕ} (hK : 2 ≤ K) (hodd : K%2 = 1)
    (hP : 0 < P) (hdiv : ∀ d, 0<d → d≤K → d∣P)
    (hL : (K+1)*(2*((m+1)*P)+1) ≤ L/2) :
    m+1 ≤ ((range (L+1)).filter (fun x => degree L K x = peak L K)).card := by
  let W := (m+1)*P
  have hPW : P ≤ W := by dsimp [W]; rw [Nat.succ_mul]; omega
  have hL' : (K+1)*(2*P+1) ≤ L/2 :=
    (Nat.mul_le_mul_left (K+1) (show 2*P+1 ≤ 2*W+1 by omega)).trans hL
  have hW : W ≤ L/2 := by
    change (K+1)*(2*W+1) ≤ L/2 at hL
    rw [Nat.succ_mul] at hL
    omega
  have hne : (range P).Nonempty := ⟨0,mem_range.mpr hP⟩
  obtain ⟨r,hr,hmax⟩ := exists_mem_eq_sup _ hne (fun r => half L K (L/2-r))
  have hrP := mem_range.mp hr
  have hp : peak L K = half L K (L/2-r) := (peak_eq_center hK hP hdiv hL').trans hmax
  let loc := fun i => L/2-(r+i*P)
  have hpos (i : ℕ) (hi : i < m+1) : r+i*P < W := by
    have hh := Nat.mul_le_mul_right P (show i ≤ m by omega)
    dsimp [W]; rw [Nat.succ_mul]; omega
  have eqdeg (i : ℕ) (hi : i < m+1) : degree L K (loc i) = peak L K := by
    have hbound := hpos i hi
    have c := centered_bounds hL hbound
    have c0 := centered_bounds hL (show r<W by omega)
    have hab : loc i ≤ L/2-r := by dsimp [loc]; omega
    have diff : (L/2-r)-loc i = i*P := by dsimp [loc]; omega
    rw [degree_half L K (loc i) hK (by dsimp [loc]; omega),hp]
    unfold half
    rw [if_neg (by omega : ¬K%2=0),if_neg (by omega : ¬K%2=0)]
    apply congrArg (·+0)
    apply sum_congr rfl
    intro j hj
    have hh := mem_range.mp hj
    have hjt : j<K-j := by omega
    rw [pair_central hjt c.1 c.2,pair_central hjt c0.1 c0.2]
    apply relaxed_same hab (by omega)
    rw [diff]
    exact dvd_mul_of_dvd_right (hdiv _ (by omega) (by omega)) _
  have inj : Set.InjOn loc (range (m+1) : Finset ℕ) := by
    intro i hi j hj eq
    have hi' := hpos i (mem_range.mp hi)
    have hj' := hpos j (mem_range.mp hj)
    change L/2-(r+i*P) = L/2-(r+j*P) at eq
    apply Nat.eq_of_mul_eq_mul_right hP
    omega
  have sub : (range (m+1)).image loc ⊆ (range (L+1)).filter (fun x => degree L K x = peak L K) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [loc];omega),eqdeg _ (mem_range.mp hi)⟩
  have hc := card_le_card sub
  simpa [card_image_of_injOn inj] using hc

/-- Upper half of the denominators in the paired slots. For even progression
length K+1 its floor sum gives the exact eventual maximum degree. -/
def evenSum (L K : ℕ) : ℕ := ∑ j ∈ range ((K+1)/2), L/(K-j)

theorem even_peak_formula {L K P : ℕ} (hK : 2 ≤ K) (hodd : K%2=1)
    (hP : 0<P) (hdiv : ∀ d, 0<d → d≤K → d∣P)
    (hL : (K+1)*(2*P+1) ≤ L/2) : peak L K=evenSum L K := by
  rw [peak_eq_center hK hP hdiv hL]
  have rhs (r : ℕ) : half L K (L/2-r) ≤ evenSum L K := by
    simp only [half,if_neg (by omega : ¬K%2=0),Nat.add_zero,evenSum]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    exact (pair_le_relaxed ..).trans (rounded L (L/2-r) (K-j) (by omega) (by omega)).1
  apply le_antisymm (Finset.sup_le (fun r _ => rhs r))
  let r := (L/2)%P
  have hr : r<P := Nat.mod_lt _ hP
  have hc := centered_bounds hL hr
  have hrem := Nat.mod_add_div (L/2) P
  have he : L/2-r = P*((L/2)/P) := by dsimp [r];omega
  have exactHalf : half L K (L/2-r)=evenSum L K := by
    simp only [half,if_neg (by omega : ¬K%2=0),Nat.add_zero,evenSum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [pair_central (by omega) hc.1 hc.2]
    have dvd : K-j ∣ L/2-r := he ▸ dvd_mul_of_dvd_left (hdiv _ (by omega) (by omega)) _
    unfold relaxed
    rw [←Nat.add_div_of_dvd_right dvd]
    congr 1;omega
  rw [←exactHalf]
  exact Finset.le_sup (f:=fun r => half L K (L/2-r)) (mem_range.mpr hr)

lemma evenSum_increment (L K : ℕ) (_hK : 2 ≤ K) :
    evenSum (L+1) K = evenSum L K+
      ((range ((K+1)/2)).filter (fun j => K-j ∣ L+1)).card := by
  unfold evenSum
  have count : ((range ((K+1)/2)).filter (fun j => K-j ∣ L+1)).card =
      ∑ j ∈ range ((K+1)/2), if K-j ∣ L+1 then 1 else 0 := by simp
  rw [count,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases hd : K-j ∣ L+1
  · rw [Nat.succ_div_of_dvd hd,if_pos hd]
  · rw [Nat.succ_div_of_not_dvd hd,if_neg hd,Nat.add_zero]

lemma evenSum_period {T K C M : ℕ} (hK : 2≤K) (hT : ∀ L≥M, evenSum (L+T) K=evenSum L K+C)
    (P : ℕ) (hp : 0<P) (hd : ∀ j ∈ range ((K+1)/2), K-j ∣ P) :
    ∀ j ∈ range ((K+1)/2), K-j ∣ T := by
  let x := P*(M+2)-1
  have bound : M+2 ≤ P*(M+2) := by
    simpa using Nat.mul_le_mul_right (M+2) (show 1≤P by omega)
  have xm : M≤x := by dsimp [x];omega
  have xe : x+1=P*(M+2) := by dsimp [x];omega
  have all : ∀ j ∈ range ((K+1)/2), K-j ∣ x+1 := by
    intro j hj;rw [xe];exact dvd_mul_of_dvd_left (hd j hj) _
  have a:=hT x xm
  have b:=hT (x+1) (by omega)
  rw [show x+1+T=x+T+1 by omega,evenSum_increment _ _ hK,evenSum_increment _ _ hK] at b
  rw [filter_true_of_mem (fun j hj => all j hj)] at b
  have eq : ((range ((K+1)/2)).filter (fun j => K-j∣x+T+1)).card
      = (range ((K+1)/2)).card := by omega
  have sets := eq_of_subset_of_card_le (filter_subset (fun j => K-j∣x+T+1) (range ((K+1)/2))) eq.ge
  intro j hj
  have mem : j∈(range ((K+1)/2)).filter (fun j => K-j∣x+T+1) := by rw [sets];exact hj
  have dv:= (mem_filter.mp mem).2
  rw [show x+T+1=(x+1)+T by omega] at dv
  exact (Nat.dvd_add_right (all j hj)).mp dv

/-- Exactly the common multiples of the upper-half denominators are eventual
additive periods. Their least positive value is the lcm of these numbers. -/
theorem even_period_iff {K T : ℕ} (hK : 2≤K) (hodd : K%2=1) :
    (∃ C M, ∀ L≥M, peak (L+T) K=peak L K+C) ↔
      ∀ j ∈ range ((K+1)/2), K-j∣T := by
  let P:=K.factorial
  have hp : 0<P := Nat.factorial_pos _
  have hd : ∀ d, 0<d → d≤K → d∣P := fun d pos le => Nat.dvd_factorial pos le
  let M:=2*((K+1)*(2*P+1))
  have eq (L : ℕ) (hl : M≤L) : peak L K=evenSum L K :=
    even_peak_formula hK hodd hp hd (by dsimp [M] at hl;omega)
  constructor
  · rintro ⟨C,N,h⟩
    refine evenSum_period (C:=C) (M:=max N M) hK ?_ P hp ?_
    · intro L hl
      rw [←eq _ (by omega),←eq _ (by omega)]
      exact h _ (by omega)
    · intro j hj
      have := mem_range.mp hj
      exact hd _ (by omega) (by omega)
  · intro ht
    refine ⟨evenSum T K,M,?_⟩
    intro L hl
    rw [eq _ (by omega),eq _ hl]
    unfold evenSum
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun j hj => Nat.add_div_of_dvd_left (ht j hj))


def oddSlope (h : ℕ) : ℚ :=
  (∑ j ∈ range h, (1:ℚ)/(2*h-j:ℕ)) + 1/(2*(h:ℚ))

lemma slope_expand (L h : ℕ) :
    (L:ℚ)*oddSlope h = (∑ j ∈ range h, (L:ℚ)/(2*h-j:ℕ)) + (L:ℚ)/(2*(h:ℚ)) := by
  simp [oddSlope,mul_add,mul_sum,div_eq_mul_inv]

lemma floor_bound (x d : ℕ) (hd : 0<d) : ((x/d:ℕ):ℚ) ≤ (x:ℚ)/d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : 0 < (d:ℚ))).mpr
  exact_mod_cast Nat.div_mul_le_self x d

lemma floor_exact (x d : ℕ) (hd : 0<d) : ((x/d:ℕ):ℚ) = (x:ℚ)/d ↔ d∣x := by
  rw [eq_div_iff (by exact_mod_cast hd.ne' : (d:ℚ)≠0)]
  constructor
  · intro h
    have e : x/d*d=x := by exact_mod_cast h
    exact ⟨x/d,by rw [Nat.mul_comm];exact e.symm⟩
  · intro h
    exact_mod_cast Nat.div_mul_cancel h

lemma odd_max_rep (L h : ℕ) (hh : 0<h) :
    ∃ a, 2*a≤L ∧ peak L (2*h)=oddHalf L h a := by
  obtain ⟨x,hx,e⟩:=exists_mem_eq_sup _ (show (range (L+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) (degree L (2*h))
  have le:=mem_range.mp hx
  exact ⟨min x (L-x),by omega,e.trans (degree_odd L h x hh (by omega))⟩

lemma pair_linear (L h j a : ℕ) (hj : j<h) (ha : 2*a≤L) :
    (pair L (2*h) j a : ℚ) ≤ (L:ℚ)/(2*h-j:ℕ) := by
  have m := (pair_le_relaxed L (2*h) j a).trans (rounded L a (2*h-j) (by omega) (by omega)).1
  exact (show (pair L (2*h) j a : ℚ) ≤ ((L/(2*h-j):ℕ):ℚ) by exact_mod_cast m).trans
    (floor_bound _ _ (by omega))

lemma odd_central_ratio {L h a : ℕ} (hh : 0<h) :
    (a:ℚ)/h ≤ (L:ℚ)/(2*h) ↔ 2*a≤L := by
  have hr : (0:ℚ)<h := by exact_mod_cast hh
  rw [div_le_div_iff₀ hr (by positivity)]
  constructor
  · intro hx
    have : (2:ℚ)*a≤L := by nlinarith [mul_pos (show 0<(h:ℚ) from hr) (show 0<(1:ℚ) by decide)]
    exact_mod_cast this
  · intro hx
    have : (2:ℚ)*a≤L := by exact_mod_cast hx
    nlinarith [mul_nonneg (sub_nonneg.mpr this) hr.le]

lemma odd_linear (L h : ℕ) (hh : 0<h) : (peak L (2*h):ℚ) ≤ (L:ℚ)*oddSlope h := by
  obtain ⟨a,ha,e⟩:=odd_max_rep L h hh
  rw [e,oddHalf,slope_expand,Nat.cast_add,Nat.cast_sum]
  exact add_le_add (sum_le_sum (fun j hj=>pair_linear L h j a (mem_range.mp hj) ha))
    ((floor_bound a h hh).trans ((odd_central_ratio hh).mpr ha))

lemma midpoint_pair (a h j : ℕ) (hj : j<h) :
    pair (2*a) (2*h) j a = a/(2*h-j)+a/(2*h-j) := by
  rw [pair_central (W:=0) (by omega) (by simp) (by omega)]
  simp [relaxed,show 2*a-a=a by omega]

def oddGrid (h b : ℕ) : Prop := h∣b ∧ ∀ j<h, (2*h-j)∣b

theorem odd_contact {L h : ℕ} (hh : 0<h) :
    (peak L (2*h):ℚ) = (L:ℚ)*oddSlope h ↔
       ∃ a, L=2*a ∧ oddGrid h a := by
  have hr : (0:ℚ)<h := by exact_mod_cast hh
  constructor
  · intro contact
    obtain ⟨a,ha,e⟩:=odd_max_rep L h hh
    rw [e,oddHalf,slope_expand,Nat.cast_add,Nat.cast_sum] at contact
    have each:=fun j (hj:j∈range h) => pair_linear L h j a (mem_range.mp hj) ha
    have sums:=sum_le_sum each
    have mid:=floor_bound a h hh
    have cap:=(odd_central_ratio hh).mpr ha
    have tight : (a:ℚ)/h=(L:ℚ)/(2*h) := by linarith
    have ae : L=2*a := by
      have := (div_eq_div_iff (by positivity : (h:ℚ)≠0) (by positivity : 2*(h:ℚ)≠0)).mp tight
      have e' : (2:ℚ)*a=L := by
        exact mul_right_cancel₀ hr.ne' (show (2*(a:ℚ))*h=(L:ℚ)*h by linarith only [this])
      exact_mod_cast e'.symm
    have middle : ((a/h:ℕ):ℚ)=(a:ℚ)/h := by linarith
    refine ⟨a,ae,(floor_exact a h hh).mp middle,?_⟩
    intro j hj
    have eachEq : (pair L (2*h) j a:ℚ)=(L:ℚ)/(2*h-j:ℕ) := by
      by_contra ne
      have strict:=sum_lt_sum each ⟨j,mem_range.mpr hj,lt_of_le_of_ne (each j (mem_range.mpr hj)) ne⟩
      linarith
    rw [ae,midpoint_pair _ _ _ hj,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at eachEq
    apply (floor_exact a (2*h-j) (by omega)).mp
    linarith only [show 2*(a:ℚ)/(2*h-j:ℕ)=(a:ℚ)/(2*h-j:ℕ)+(a:ℚ)/(2*h-j:ℕ) by ring,eachEq]
  · rintro ⟨a,rfl,dh,da⟩
    apply le_antisymm (odd_linear _ h hh)
    have val : degree (2*a) (2*h) a = oddHalf (2*a) h a := by
      simpa [oddDegree,show 2*a-a=a by omega] using degree_odd (2*a) h a hh (by omega)
    have lo : degree (2*a) (2*h) a ≤ peak (2*a) (2*h) :=
      Finset.le_sup (f:=degree (2*a) (2*h)) (mem_range.mpr (by omega))
    rw [val] at lo
    apply le_trans _ (show (oddHalf (2*a) h a:ℚ) ≤ (peak (2*a) (2*h):ℚ) by exact_mod_cast lo)
    apply le_of_eq
    rw [slope_expand,oddHalf,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have hd:=mem_range.mp hj
      rw [midpoint_pair _ _ _ hd,Nat.cast_add,(floor_exact a _ (by omega)).mpr (da j hd)]
      ring
    · rw [(floor_exact a h hh).mpr dh]
      field_simp

lemma upper_denoms {K b : ℕ} (_hK : 0<K)
    (hi : ∀ e, K/2<e → e≤K → e∣b) : ∀ d, 0<d → d≤K → d∣b := by
  intro d hd hdK
  by_cases big : K/2 < d
  · exact hi d big hdK
  let e:=d*(K/d)
  have de : d∣e := dvd_mul_right ..
  have eq := Nat.mod_add_div K d
  have rem := Nat.mod_lt K hd
  have he : K/2 < e := by dsimp [e];omega
  exact de.trans (hi _ he (by dsimp [e];omega))

lemma oddGrid_all {h b : ℕ} (hh : 0<h) :
    oddGrid h b ↔ ∀ d, 0<d → d≤2*h → d∣b := by
  constructor
  · rintro ⟨_,half⟩
    apply upper_denoms (by omega : 0<2*h)
    intro e he he'
    have j : 2*h-e<h := by omega
    simpa [show 2*h-(2*h-e)=e by omega] using half _ j
  · intro a
    exact ⟨a _ hh (by omega),fun j hj => a _ (by omega) (by omega)⟩

lemma additive_slope {f : ℕ → ℕ} {D T C N : ℕ} {s : ℚ} (hd : 0<D)
    (ray : ∀ n, (f (D*n):ℚ)=(D*n:ℕ)*s)
    (period : ∀ n≥N, f (n+T)=f n+C) : (C:ℚ)=(T:ℚ)*s := by
  let m:=D*(N+1)
  have hm : N ≤ m := by
    have h:=Nat.mul_le_mul_right (N+1) (show 1≤D by omega)
    change N ≤ D*(N+1);simp only [one_mul] at h;omega
  have iter (q : ℕ) : f (m+q*T)=f m+q*C := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,period _ (by omega),ih]
      omega
  have it : (f (m+D*T):ℚ)=(f m:ℚ)+(D:ℚ)*C := by exact_mod_cast iter D
  have mx : m+D*T=D*(N+1+T) := by dsimp [m];ring
  rw [mx,ray,show m=D*(N+1) by rfl,ray] at it
  push_cast at it
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne' : (D:ℚ)≠0)
    (show (D:ℚ)*C=D*((T:ℚ)*s) by linarith only [it])

/-- For odd progression length 2h+1 the least positive additive period is
twice lcm(1,...,2h). All periods, including zero, are classified here. -/
theorem odd_period_iff {h T : ℕ} (hh : 0<h) :
    (∃ C M, ∀ L≥M, peak (L+T) (2*h)=peak L (2*h)+C) ↔
      2*Nat.lcmUpto (2*h) ∣ T := by
  let P := Nat.lcmUpto (2*h)
  have pos : 0<P := Nat.lcmUpto_pos _
  have divP {d : ℕ} (hd : 0<d) (he : d≤2*h) : d∣P :=
    Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hd,he⟩)
  have grid (n : ℕ) : oddGrid h (P*n) :=
    (oddGrid_all hh).mpr (fun d hd he => dvd_mul_of_dvd_left (divP hd he) _)
  have ray (n : ℕ) : (peak ((2*P)*n) (2*h):ℚ)=((2*P)*n:ℕ)*oddSlope h :=
    (odd_contact hh).mpr ⟨P*n,by ring,grid n⟩
  constructor
  · rintro ⟨C,N,period⟩
    have slope := additive_slope (f:=fun L => peak L (2*h)) (by omega : 0<2*P) ray period
    let m:=(2*P)*(N+1)
    have hn : N ≤ m := by
      have he:=Nat.mul_le_mul_right (N+1) (show 1≤2*P by omega)
      dsimp [m];simp only [one_mul] at he;omega
    have eq : (peak (m+T) (2*h):ℚ)=(m+T:ℕ)*oddSlope h := by
      rw [period m hn,Nat.cast_add,show m=(2*P)*(N+1) by rfl,ray,slope,Nat.cast_add]
      ring
    obtain ⟨b,eb,gb⟩:=(odd_contact hh).mp eq
    have pb : P∣b := by
      apply Finset.lcm_dvd;intro d hd
      exact (oddGrid_all hh).mp gb d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    have dvd : 2*P ∣ m+T := eb ▸ Nat.mul_dvd_mul_left 2 pb
    exact (Nat.dvd_add_right (show 2*P ∣ m from dvd_mul_right ..)).mp dvd
  · rintro ⟨q,hq⟩
    by_cases hz : q=0
    · subst q;simp at hq;subst T;exact ⟨0,0,by simp⟩
    let b:=P*q
    have hb : 0<b := Nat.mul_pos pos (by omega)
    have ht : T=2*b := by dsimp [b];rw [hq];ring
    have hd : ∀ d, 0<d → d≤2*h → d∣b := fun d h1 h2 =>
      dvd_mul_of_dvd_left (divP h1 h2) _
    refine ⟨jump (2*h) b,2*((2*h+1)*(2*b+1)),?_⟩
    intro L hl
    rw [ht]
    exact peak_shift (by omega) hb hd (by omega)


theorem even_lcm_period_iff {K T : ℕ} (hK : 2≤K) (hodd : K%2=1) :
    (∃ C M, ∀ L≥M, peak (L+T) K=peak L K+C) ↔ Nat.lcmUpto K ∣ T := by
  rw [even_period_iff hK hodd]
  constructor
  · intro h
    apply Finset.lcm_dvd
    intro d hd
    apply upper_denoms (by omega : 0<K) _ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    intro e hlow hhigh
    have hj : K-e ∈ range ((K+1)/2) := mem_range.mpr (by omega)
    simpa [show K-(K-e)=e by omega] using h (K-e) hj
  · intro h j hj
    have := mem_range.mp hj
    have d : K-j ∣ Nat.lcmUpto K :=
      Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨by omega,by omega⟩)
    exact d.trans h

/-- The maximum number of progressions through a point has an eventual
additive period T exactly when T is divisible by the indicated integer.
The progression length is K+1 and the ground interval has L+1 points. -/
theorem peak_period_iff {K T : ℕ} (hK : 2≤K) :
    (∃ C M, ∀ L≥M, peak (L+T) K=peak L K+C) ↔
      (if K%2=0 then 2*Nat.lcmUpto K else Nat.lcmUpto K) ∣ T := by
  by_cases e : K%2=0
  · rw [if_pos e]
    obtain ⟨h,rfl⟩ : ∃ h, K=2*h := ⟨K/2,by omega⟩
    exact odd_period_iff (by omega)
  · rw [if_neg e]
    exact even_lcm_period_iff hK (by omega)

end APDegrees
#print axioms APDegrees.five_term_period_sharp
#print axioms APDegrees.five_term_last_exception
#print axioms APDegrees.five_all_periods
#print axioms APDegrees.even_peak_multiplicity
#print axioms APDegrees.odd_contact
#print axioms APDegrees.even_peak_formula
#print axioms APDegrees.peak_period_iff
