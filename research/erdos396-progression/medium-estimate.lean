import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1
import Mathlib
/-! Uniform medium-prime exception bound in every smooth progression. Uses the parent progression congruence count by @ChristFollower873461 and adapts the factorial-weight and word estimates from #41708. -/
namespace MovingWindow
open Finset

/-- Without a base-p carry no digit lies in the upper half of the digit alphabet. -/
theorem low_digit {n p : ℕ} (hp : p.Prime) (no : ¬p ∣ n.centralBinom) (j : ℕ) :
    n/p^j%p < (p+1)/2 := by
  by_contra! big
  have hzero : n.centralBinom.factorization p=0 :=
    by by_contra nz; exact no (Nat.dvd_of_factorization_pos nz)
  let B:=Nat.log p (n+n)+j+2
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (show Nat.log p (n+n)<B by dsimp [B];omega)] at hzero
  have partialSum:=Nat.div_mul_le_self (n%p^(j+1)) (p^j)
  have eq : n%p^(j+1)/p^j=n/p^j%p := by rw [pow_succ,Nat.mod_mul_right_div_self]
  rw [eq] at partialSum
  have h := Nat.mul_le_mul_right (p^j) (show p ≤ n/p^j%p+n/p^j%p by omega)
  rw [←pow_succ',Nat.add_mul] at h
  have mem : j+1 ∈ (Ico 1 B).filter (fun i => p^i ≤ n%p^i+n%p^i) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by dsimp [B];omega⟩,by omega⟩
  have := card_pos.mpr ⟨_,mem⟩
  omega

def halfWords (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | h+1 => (range ((p+1)/2) ×ˢ halfWords p h).image (fun u => p*u.2+u.1)

theorem word_count (p h : ℕ) : (halfWords p h).card ≤ ((p+1)/2)^h := by
  induction h with
  | zero => simp [halfWords]
  | succ h ih =>
    rw [halfWords,pow_succ']
    exact card_image_le.trans (by rw [card_product,card_range];exact Nat.mul_le_mul_left _ ih)

theorem word_mod {p : ℕ} (hp : 0 < p) (h x : ℕ)
    (digits : ∀ j < h, x/p^j%p < (p+1)/2) : x%p^h ∈ halfWords p h := by
  induction h generalizing x with
  | zero => simp [halfWords,Nat.mod_one]
  | succ h ih =>
    have hd : x%p < (p+1)/2 := by simpa using digits 0 (Nat.succ_pos _)
    have hq : x/p%p^h ∈ halfWords p h := ih (x/p) (fun j hj => by
      simpa only [Nat.div_div_eq_div_mul, ←pow_succ'] using digits (j+1) (by omega))
    apply mem_image.mpr
    refine ⟨(x%p,x/p%p^h),mem_product.mpr ⟨mem_range.mpr hd,hq⟩,?_⟩
    have eq:=Nat.div_add_mod (x%p^(h+1)) p
    rw [show p^(h+1)=p*p^h by rw [pow_succ'],Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right ..)] at eq
    simpa only [pow_succ'] using eq

end MovingWindow
namespace MovingWindow
open Finset

/-- The first term of Legendre's factorial valuation formula. -/
theorem first_factorial_term (N p : ℕ) (hp : p.Prime) : N/p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N+2 by omega)]
  simpa only [pow_one] using (single_le_sum (f:=fun i => N/p^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p N+2) from mem_Ico.mpr ⟨le_rfl,by omega⟩))

/-- A factorial supplies the needed logarithmic prime weight without any
asymptotic prime counting theorem. -/
theorem prime_weight (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ N) :
    (∑ p ∈ P, (N/p)*(Nat.log 2 p+1)) ≤ 2*N*(Nat.log 2 N+1) := by
  have positive (p : ℕ) (hp : p ∈ P) : 1 ≤ Nat.log 2 p :=
    Nat.le_log_of_pow_le (by decide) (by simpa using (hP p hp).1.two_le)
  have sub : P ⊆ N.factorial.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1,Nat.dvd_factorial (hP p hp).1.pos (hP p hp).2,N.factorial_ne_zero⟩
  have power : 2^(∑ p ∈ P, (N/p)*Nat.log 2 p) ≤ 2^(N*(Nat.log 2 N+1)) := calc
    _ = ∏ p ∈ P, (2^(Nat.log 2 p))^(N/p) := by
      simp_rw [←pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ ∏ p ∈ P, p^(N.factorial.factorization p) := by
      apply prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (hP p hp).1.ne_zero) _).trans
        (Nat.pow_le_pow_right (hP p hp).1.pos (first_factorial_term N p (hP p hp).1))
    _ ≤ ∏ p ∈ N.factorial.primeFactors, p^(N.factorial.factorization p) :=
      prod_le_prod_of_subset_of_one_le' sub (fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
    _ = N.factorial := (Nat.prod_primeFactors_pow_factorization N.factorial_ne_zero).symm
    _ ≤ N^N := Nat.factorial_le_pow N
    _ ≤ (2^(Nat.log 2 N+1))^N := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _
    _ = _ := by rw [←pow_mul,Nat.mul_comm]
  have bound : (∑ p ∈ P, (N/p)*Nat.log 2 p) ≤ N*(Nat.log 2 N+1) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp power
  calc
    _ ≤ ∑ p ∈ P, 2*((N/p)*Nat.log 2 p) := sum_le_sum (fun p hp => by
      have := Nat.mul_le_mul_left (N/p) (show Nat.log 2 p+1 ≤ 2*Nat.log 2 p by have:=positive p hp;omega)
      nlinarith only [this])
    _ = 2 * ∑ p ∈ P, (N/p)*Nat.log 2 p := (mul_sum ..).symm
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 bound

end MovingWindow
namespace MovingWindow
open Finset

/-- Exponential decay of the fraction of words with no carry absorbs
the logarithmic prime weight and the requested reciprocal density. -/
theorem decay (h : ℕ) (hh : 64 ≤ h) : 1024*(h+2)^2*2^h ≤ 3^h := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have step : 2*(h+1+2)^2 ≤ 3*(h+2)^2 := by nlinarith
    calc
      _ = (1024*2^h)*(2*(h+1+2)^2) := by rw [pow_succ];ring
      _ ≤ (1024*2^h)*(3*(h+2)^2) := Nat.mul_le_mul_left _ step
      _ = 3*(1024*(h+2)^2*2^h) := by ring
      _ ≤ 3^(h+1) := by simpa only [pow_succ'] using Nat.mul_le_mul_left 3 ih

end MovingWindow
namespace MovingWindow
theorem divisor_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with last|prev
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,hd⟩:=ih prev
      exact ⟨i,by omega,hd⟩

end MovingWindow
namespace Progression396
open Finset MovingWindow

theorem progression_words (T p i h A : ℕ) (hp : p.Prime) (hi : i < p)
    (posA : 0 < A) (cop : p.Coprime A) (fits : p^h ≤ T/p) :
    let F := (range T).filter (fun t => (A*(t+1)-1)%p=i ∧ ¬p ∣ (A*(t+1)-1).centralBinom)
    F.card*3^h ≤ 2*(T/p)*2^h := by
  classical
  intro F
  let D := p*p^h
  let M := T/p
  let Q := M/p^h
  let holes := fun v : ℕ => (range T).filter (fun t => A*(t+1) ≡ p*v+i+1 [MOD D])
  have dc : D.Coprime A := cop.mul_left (cop.pow_left _)
  have counts (v : ℕ) : (holes v).card ≤ Q+1 := by
    simpa only [holes,Q,M,D,Nat.div_div_eq_div_mul] using
      (OMA.R_Erdos396_erdos_396_R2.congruence_count A T D (p*v+i+1) dc)
  have sub : F ⊆ (halfWords p h).biUnion holes := by
    intro t ht
    obtain ⟨ht,res,no⟩ := mem_filter.mp ht
    let n := A*(t+1)-1
    have w := word_mod hp.pos h (n/p) (fun j _ => by
      simpa only [Nat.div_div_eq_div_mul,←pow_succ'] using low_digit hp no (j+1))
    refine mem_biUnion.mpr ⟨(n/p)%p^h,w,mem_filter.mpr ⟨ht,?_⟩⟩
    have base := ((Nat.mod_modEq (n/p) (p^h)).symm.mul_left' p).add_right (i+1)
    have prodpos : 0 < A*(t+1) := Nat.mul_pos posA (by omega)
    have nd := Nat.div_add_mod n p
    change n%p=i at res
    have eq : A*(t+1)=p*(n/p)+(i+1) := by dsimp [n] at *;omega
    rw [eq]
    simpa only [Nat.add_assoc,D] using base
  have card : F.card ≤ (Q+1)*((p+1)/2)^h := calc
    _ ≤ ∑ v ∈ halfWords p h,(holes v).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _v ∈ halfWords p h,(Q+1) := sum_le_sum (fun v _ => counts v)
    _ = (Q+1)*(halfWords p h).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (word_count ..)
  have ratio : 3*((p+1)/2) ≤ 2*p := by have:=hp.two_le;omega
  have powRatio:=Nat.pow_le_pow_left ratio h
  rw [mul_pow,mul_pow] at powRatio
  have qM : Q*p^h ≤ M := Nat.div_mul_le_self M (p^h)
  have qpos : 0 < Q := Nat.div_pos fits (pow_pos hp.pos _)
  calc
    _ ≤ ((Q+1)*((p+1)/2)^h)*3^h := Nat.mul_le_mul_right _ card
    _ = (Q+1)*(3^h*((p+1)/2)^h) := by ring
    _ ≤ (Q+1)*(2^h*p^h) := Nat.mul_le_mul_left _ powRatio
    _ ≤ 2*M*2^h := by
      have a:=Nat.mul_le_mul_right (2^h*p^h) (show Q+1 ≤ 2*Q by omega)
      have b:=Nat.mul_le_mul_right (2*2^h) qM
      nlinarith only [a,b]
end Progression396
namespace Progression396
open Finset MovingWindow
theorem per_prime {N p i d A : ℕ} (hA : 0 < A) (cop : p.Coprime A) (hd : 66 ≤ d) (hp : p.Prime) (hi : i < p) (fits : p^d ≤ N) :
    let F:=(range N).filter (fun t => (A*(t+1)-1)%p=i ∧ ¬p ∣ (A*(t+1)-1).centralBinom)
    (512*d*(Nat.log 2 N+1))*F.card ≤ (N/p)*(Nat.log 2 p+1) := by
  intro F
  let M:=N/p
  let h:=Nat.log p M
  have dp : 0 < d := by omega
  have e : p^(d-1)*p=p^d := by rw [←pow_succ,Nat.sub_add_cancel dp]
  have g : p^(d-1) ≤ M := (Nat.le_div_iff_mul_le hp.pos).mpr (e ▸ fits)
  have hlow : d-1 ≤ h := Nat.le_log_of_pow_le hp.one_lt g
  have pos := pow_pos hp.pos (d-1)
  have hM : M ≠ 0 := by omega
  have upper : N < p^(h+2) := by
    have t := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_pow_succ_log_self hp.one_lt M)
    simpa only [pow_succ (n:=h+1)] using t
  let Lp:=Nat.log 2 p+1
  let LN:=Nat.log 2 N+1
  have length : LN ≤ (h+2)*Lp := by
    have pp : p ≤ 2^Lp := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
    have hi2 : N < 2^((h+2)*Lp) := calc
      N < p^(h+2) := upper
      _ ≤ (2^Lp)^(h+2) := Nat.pow_le_pow_left pp _
      _ = _ := by rw [←pow_mul,Nat.mul_comm]
    apply Nat.succ_le_of_lt
    by_contra! fail
    exact (Nat.not_lt_of_ge (Nat.pow_le_of_le_log (by have := pow_pos hp.pos d;omega) fail)) hi2
  have word:=progression_words N p i h A hp hi hA cop (Nat.pow_log_le_self p hM)
  change F.card*3^h ≤ 2*M*2^h at word
  have poly : 1024*d*(h+2)*2^h ≤ 3^h := calc
    _ ≤ 1024*(h+2)^2*2^h := by
      have := Nat.mul_le_mul_right (1024*(h+2)*2^h) (show d ≤ h+2 by omega)
      nlinarith only [this]
    _ ≤ _ := decay h (by omega)
  have bound : 512*d*(h+2)*F.card ≤ M := by
    have z : (1024*d*(h+2)*F.card)*2^h ≤ (2*M)*2^h := calc
      _ = F.card*(1024*d*(h+2)*2^h) := by ring
      _ ≤ F.card*3^h := Nat.mul_le_mul_left _ poly
      _ ≤ _ := word
    have z' := Nat.le_of_mul_le_mul_right z (by positivity)
    nlinarith only [z']
  calc
    _ ≤ (512*d*((h+2)*Lp))*F.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ length)
    _ = (512*d*(h+2)*F.card)*Lp := by ring
    _ ≤ M*Lp := Nat.mul_le_mul_right _ bound

end Progression396
namespace Progression396
open Finset MovingWindow
theorem uniform_medium (k B M d N : ℕ) (hB : k < B) (hM : k+1 < M)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) (hd : 66 ≤ d) :
    ∃ E : Finset ℕ, (256*d)*E.card ≤ (k+1)*N ∧
      ∀ t < N, ∀ p : ℕ, p.Prime → B < p → p^d ≤ N →
        let n := M*(t+1)-1
        p ∣ n.descFactorial (k+1) → ¬p ∣ n.centralBinom → t ∈ E := by
  classical
  let P:=(range (N+1)).filter (fun p => p.Prime ∧ B<p ∧ p^d ≤ N)
  let F:=fun i p : ℕ => (range N).filter (fun t => (M*(t+1)-1)%p=i ∧ ¬p ∣ (M*(t+1)-1).centralBinom)
  let E:=fun i : ℕ => P.biUnion (F i)
  let l:=Nat.log 2 N+1
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ N := by
    obtain ⟨hm,hp,_,_⟩:=mem_filter.mp hp
    exact ⟨hp,Nat.le_of_lt_succ (mem_range.mp hm)⟩
  have budget i (hi : i ∈ range (k+1)) : 256*d*(E i).card ≤ N := by
    have sumB : (512*d*l)*(E i).card ≤ 2*N*l := calc
      _ ≤ (512*d*l)*(∑ p ∈ P, (F i p).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, (512*d*l)*(F i p).card := mul_sum .. 
      _ ≤ ∑ p ∈ P, (N/p)*(Nat.log 2 p+1) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,hp,lower,cut⟩:=mem_filter.mp hp
        have cop : p.Coprime M := (hp.coprime_iff_not_dvd).mpr (fun dv => (Nat.not_le_of_gt lower) (smooth p hp dv))
        exact per_prime (by omega : 0<M) cop hd hp (by have := mem_range.mp hi;omega) cut
      _ ≤ _ := prime_weight N P pp
    have eq : (512*d*(E i).card)*l=(512*d*l)*(E i).card := by ring
    have z:=Nat.le_of_mul_le_mul_right (eq ▸ sumB) (by dsimp [l];omega)
    nlinarith only [z]
  refine ⟨(range (k+1)).biUnion E,?_,?_⟩
  · calc
      (256*d)*((range (k+1)).biUnion E).card ≤ (256*d)*(∑ i ∈ range (k+1), (E i).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range (k+1), (256*d)*(E i).card := mul_sum ..
      _ ≤ ∑ _i ∈ range (k+1), N := sum_le_sum budget
      _ = _ := by simp
  · intro t ht p hp large cut
    dsimp only
    intro divides no
    let n := M*(t+1)-1
    have low := Nat.le_mul_of_pos_right M (by omega : 0<t+1)
    have h18 : k+1 ≤ n := by dsimp [n];omega
    obtain ⟨i,hi,dv⟩:=MovingWindow.divisor_offset (n:=n) hp (k+1) divides
    obtain ⟨v,eq⟩:=dv
    have residue : n%p=i := by
      rw [show n=i+p*v by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have pN:= (Nat.le_self_pow (by omega : d ≠ 0) p).trans cut
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,large,cut⟩,mem_filter.mpr ⟨mem_range.mpr ht,residue,no⟩⟩⟩

end Progression396
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1.H1 := Progression396.uniform_medium
