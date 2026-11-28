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

end APDegrees
