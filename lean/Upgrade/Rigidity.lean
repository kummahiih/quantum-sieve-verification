import Upgrade.Circle
import LatticeFiltration.SupportRigidity

/-!
The one-lag case in §12, for real squared moduli and the proved
complex character. Taking real parts mode by mode implements conjugate
pairing. The two exceptional modes vanish under the two-step difference.
-/
noncomputable section
namespace QS.Rigidity

open Finset SupportPrice
open scoped ComplexConjugate

variable {L w : ℕ}

def mode (L : ℕ) (k : ℤ) := chi L (30*k)

theorem mode_zero (hL : 0 < L) : mode L 0 = 1 := by
  rw [mode, mul_zero]
  exact (circle L hL).zero

theorem mode_add (hL : 0 < L) (i j : ℤ) :
    mode L (i+j) = mode L i * mode L j := by
  unfold mode
  rw [mul_add]
  exact (circle L hL).add _ _

theorem mode_conj (hL : 0 < L) (i : ℤ) : conj (mode L i) = mode L (-i) := by
  unfold mode
  rw [mul_neg]
  exact (circle L hL).conj _

theorem mode_one (hL : 0 < L) (i : ℤ) : mode L i = 1 ↔ (L:ℤ) ∣ i := by
  rw [← mode_zero hL, mode, mode, chi_primitive hL, mul_zero, sub_zero,
    ← Int.dvd_iff_emod_eq_zero, Int.mul_dvd_mul_iff_left (by decide : (30:ℤ) ≠ 0)]

theorem mode_pow (hL : 0 < L) (i : ℤ) (k : ℕ) :
    mode L (i*k) = mode L i ^ k := by
  unfold mode
  rw [← mul_assoc]
  exact (frequency (circle L hL) _ _).symm

theorem mode_kernel (hL : 0 < L) (i j : ℕ) (hi : i < L) (hj : j < L) :
    ∑ d ∈ range L, mode L (((i:ℤ)-j)*d) = if i=j then (L:ℂ) else 0 := by
  by_cases eq : i = j
  · subst j
    simp [mode_zero hL]
  · have ne : mode L ((i:ℤ)-j) ≠ 1 := by
      intro e
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((mode_one hL _).mp e) (by omega)
      omega
    have root : mode L ((i:ℤ)-j) ^ L = 1 := by
      rw [← mode_pow hL, mode_one hL]
      exact Int.dvd_mul_left _ _
    simp only [mode_pow hL, ite_eq_right eq]
    exact (mul_eq_zero.mp ((geom_sum_mul _ _).trans (sub_eq_zero.mpr root))).resolve_right
      (sub_ne_zero.mpr ne)

/-- The unnormalized Fourier transform, with positive phase. -/
def coeff (L : ℕ) (f : ℕ → ℝ) (d : ℤ) : ℂ :=
  ∑ t ∈ range L, (f t : ℂ) * mode L (t*d)

theorem parseval_complex (hL : 0 < L) (f g : ℕ → ℝ) :
    ∑ d ∈ range L, coeff L f d * conj (coeff L g d) =
      (L:ℂ) * ∑ t ∈ range L, ((f t * g t : ℝ) : ℂ) := by
  simp only [coeff, map_sum, map_mul, Complex.conj_ofReal, mode_conj hL,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i hi]
  · calc
      _ = ∑ _ ∈ range L, (f i:ℂ)*g i := by
        apply Finset.sum_congr rfl
        intro d _
        rw [show ∀ x : ℤ, (f i:ℂ)*mode L x*(g i*mode L (-x)) =
            (f i:ℂ)*g i*mode L (x + -x) by intro x; rw [mode_add hL]; ring]
        rw [add_neg_cancel, mode_zero hL, mul_one]
      _ = _ := by simp
  · intro j hj ne
    calc
      _ = (f j:ℂ)*g i * ∑ d ∈ range L, mode L (((j:ℤ)-i)*d) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [sub_mul, sub_eq_add_neg, mode_add hL]
        ring
      _ = 0 := by rw [mode_kernel hL j i (mem_range.mp hj) (mem_range.mp hi), ite_eq_right ne, mul_zero]

theorem parseval (hL : 0 < L) (f g : ℕ → ℝ) :
    ∑ d ∈ range L, (coeff L f d * conj (coeff L g d)).re =
      (L:ℝ) * ∑ t ∈ range L, f t * g t := by
  rw [← Complex.re_sum, parseval_complex hL, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

def delta (a : ℕ → ℝ) (i : ℕ) := a i - a (i+2)

theorem shift_sum (f : ℕ → ℂ) (per : ∀ i, f (L+i) = f i) :
    ∑ i ∈ range L, f (i+2) = ∑ i ∈ range L, f i := by
  have e := Finset.sum_range_add f 2 L
  rw [Nat.add_comm 2, Finset.sum_range_add, add_comm] at e
  simp only [per, Nat.add_comm 2] at e
  exact (add_left_cancel e).symm

theorem coeff_delta (hL : 0 < L) (a : ℕ → ℝ) (per : ∀ i, a (L+i) = a i) (d : ℤ) :
    coeff L (delta a) d = (1-mode L (-2*d)) * coeff L a d := by
  let f (t : ℕ) := (a t : ℂ) * mode L (t*d)
  have periodic (i : ℕ) : f (L+i) = f i := by
    unfold f
    rw [per, Nat.cast_add, add_mul, mode_add hL, (mode_one hL _).mpr (Int.dvd_mul_right _ _),
      one_mul]
  have e : ∑ i ∈ range L, (a (i+2) : ℂ) * mode L (i*d) =
      mode L (-2*d) * coeff L a d := by
    change _ = _ * (∑ i ∈ range L, f i)
    rw [← shift_sum f periodic, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [mul_left_comm, ← mode_add hL]
    push_cast
    ring_nf
  simp only [coeff, delta, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib,
    one_mul, e]

theorem coeff_period (hL : 0 < L) (a : ℕ → ℝ) (d : ℤ) :
    coeff L a (d-L) = coeff L a d := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_sub, sub_eq_add_neg, mode_add hL, (mode_one hL (-(i*(L:ℤ)))).mpr
    (by exact dvd_neg.mpr (Int.dvd_mul_left _ _)), mul_one]

theorem coeff_conj (hL : 0 < L) (a : ℕ → ℝ) (d : ℤ) :
    conj (coeff L a d) = coeff L a (-d) := by
  simp only [coeff, map_sum, map_mul, Complex.conj_ofReal, mode_conj hL, mul_neg]

theorem phase_pos (hL : 0 < L) (d : ℤ) (lo : -(L:ℤ) < 2*d) (hi : 2*d < (L:ℤ)) :
    0 < (chi L (-2*d)).re := by
  rw [chi, QS.phase, Complex.exp_ofReal_mul_I_re]
  have lo' : -(L:ℝ) < 2*d := by exact_mod_cast lo
  have hi' : 2*(d:ℝ) < L := by exact_mod_cast hi
  have pos : 0 < (30:ℝ)*L := by positivity
  have p := mul_lt_mul_of_pos_left lo' Real.pi_pos
  have q := mul_lt_mul_of_pos_left hi' Real.pi_pos
  apply Real.cos_pos_of_mem_Ioo
  push_cast
  constructor
  · rw [lt_div_iff₀ pos]
    linarith
  · rw [div_lt_iff₀ pos]
    linarith

def energy (L : ℕ) (a b : ℕ → ℝ) (d : ℤ) :=
  (coeff L (delta a) d * conj (coeff L (delta b) d)).re

theorem energy_formula (hL : 0 < L) (a b : ℕ → ℝ)
    (pa : ∀ i, a (L+i) = a i) (pb : ∀ i, b (L+i) = b i) (d : ℤ)
    (diag : coeff L b d = chi L (-2*d) * coeff L a d) :
    energy L a b d = (chi L (-2*d)).re * Complex.normSq (coeff L (delta a) d) := by
  have e : coeff L (delta b) d = chi L (-2*d) * coeff L (delta a) d := by
    rw [coeff_delta hL a pa, coeff_delta hL b pb, diag]
    ring
  unfold energy
  rw [e, map_mul, mul_left_comm, Complex.mul_conj, Complex.mul_re, Complex.conj_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem energy_special (hL : 0 < L) (a b : ℕ → ℝ)
    (pa : ∀ i, a (L+i) = a i) (d : ℤ) (div : (L:ℤ) ∣ -2*d) :
    energy L a b d = 0 := by
  rw [energy, coeff_delta hL a pa, (mode_one hL _).mpr div, sub_self, zero_mul,
    zero_mul, Complex.zero_re]

/-- §12, one tested lag. The input is the pointwise product constraint
and the tested phase comparisons for the two real rows. No spectral
identity or coefficient inequality is an assumption. -/
theorem single_carry (hw : 0 < w) (a b : ℕ → ℝ) (c : ℝ)
    (pa : ∀ i, a (2*w+i) = a i) (pb : ∀ i, b (2*w+i) = b i)
    (pos : ∀ i, 0 ≤ a i) (posb : ∀ i, 0 ≤ b i) (prod : ∀ i, a i*b i = c)
    (diag : ∀ d : ℤ, -(w:ℤ) < d → d < (w:ℤ) →
      coeff (2*w) b d = chi (2*w) (-2*d) * coeff (2*w) a d) :
    ∀ d : ℤ, -(w:ℤ) < d → d < (w:ℤ) → d ≠ 0 →
      coeff (2*w) a d = 0 ∧ coeff (2*w) b d = 0 := by
  have hL : 0 < 2*w := by omega
  have nonpos : ∑ i ∈ range (2*w), delta a i * delta b i ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have pc : 0 ≤ c := (prod i) ▸ mul_nonneg (pos i) (posb i)
    rcases pc.eq_or_lt with hz | hp
    · unfold delta
      nlinarith [prod i, prod (i+2), mul_nonneg (pos i) (posb (i+2)),
        mul_nonneg (pos (i+2)) (posb i)]
    · have ap (j : ℕ) : 0 < a j := lt_of_le_of_ne (pos j) (by
        intro e
        have h := prod j
        rw [← e, zero_mul] at h
        exact hp.ne h)
      exact SupportRigidity.reciprocal_sign _ _ _ _ _ (ap i) (ap (i+2)) hp
        (prod i) (prod (i+2))
  have bound : ∑ d ∈ range (2*w), energy (2*w) a b d ≤ 0 := by
    unfold energy
    rw [parseval hL]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) nonpos
  have nn (d : ℤ) (lo : -(w:ℤ) < d) (hi : d < (w:ℤ)) : 0 ≤ energy (2*w) a b d := by
    rw [energy_formula hL a b pa pb d (diag d lo hi)]
    exact mul_nonneg (phase_pos hL d (by omega) (by omega)).le (Complex.normSq_nonneg _)
  have nn' (d : ℕ) (hd : d ∈ range (2*w)) : 0 ≤ energy (2*w) a b d := by
    have := mem_range.mp hd
    by_cases small : d < w
    · exact nn d (by omega) (by omega)
    by_cases mid : d = w
    · rw [energy_special hL a b pa d (by exact ⟨-1, by omega⟩)]
    · have h := nn ((d:ℤ) - (2*w:ℕ)) (by omega) (by omega)
      unfold energy at h
      rw [coeff_period hL, coeff_period hL] at h
      exact h
  have zero := (Finset.sum_eq_zero_iff_of_nonneg nn').mp
    (le_antisymm bound (Finset.sum_nonneg nn'))
  have low (d : ℕ) (hd : 0 < d) (lt : d < w) : coeff (2*w) a d = 0 := by
    have ez := zero d (mem_range.mpr (by omega))
    rw [energy_formula hL a b pa pb d (diag d (by omega) (by omega))] at ez
    have nz := (phase_pos hL d (by omega) (by omega)).ne'
    have da := Complex.normSq_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left nz)
    rw [coeff_delta hL a pa] at da
    apply (mul_eq_zero.mp da).resolve_left
    intro e
    have div := (mode_one hL _).mp (sub_eq_zero.mp e).symm
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by omega)
    omega
  intro d lo hi ne
  have e : coeff (2*w) a d = 0 := by
    by_cases h : 0 < d
    · simpa [Int.toNat_of_nonneg h.le] using low d.toNat (by omega) (by omega)
    · have e := low (-d).toNat (by omega) (by omega)
      rw [Int.toNat_of_nonneg (by omega), ← coeff_conj hL] at e
      exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp e
  exact ⟨e, by rw [diag d lo hi, e, mul_zero]⟩

open SupportFourier

def row (U : ℤ → ℂ) (r : ℕ) (i : ℕ) := Complex.normSq (U (30*i+r : ℕ))

theorem row_period {U : ℤ → ℂ} (per : Periodic L U) (r i : ℕ) :
    row U r (L+i) = row U r i := by
  unfold row
  rw [show ((30*(L+i)+r : ℕ):ℤ) = ((30*i+r : ℕ):ℤ)+1*(30*L : ℕ) by omega, per]

theorem row_diag {r : ℕ} (hL : 0 < L) (hr : r < 30) {U : ℤ → ℂ}
    (sup : ∀ x : ℤ, U x ≠ 0 → x%30 = r) (d : ℤ) :
    cross (30*L) (chi L 1) bar.map U U 0 d = coeff L (row U r) d * chi L (r*d) := by
  let f (x : ℕ) := U x * bar.map (U ((x:ℤ)+0))
  have off (x : ℕ) (_ : x < 30*L) (ne : x%30 ≠ r) : f x = 0 := by
    have ux : U x = 0 := by
      by_contra e
      have := sup x e
      omega
    unfold f
    rw [ux, zero_mul]
  change total (30*L) (fun x => f x * chi L 1 ^ (d*x)) = _
  rw [one_residue 30 L r _ hr (fun i hi ne => by rw [off i hi ne, zero_mul])]
  have total_eq (n : ℕ) (g : ℕ → ℂ) : total n g = ∑ i ∈ range n, g i := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total, ih, sum_range_succ]
  rw [total_eq, coeff, sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold f row mode
  rw [add_zero, show bar.map = starRingEnd ℂ from rfl, Complex.mul_conj, chi_pow hL,
    mul_assoc, ← show ∀ a b, chi L (a+b) = chi L a * chi L b from (circle L hL).add]
  push_cast
  ring_nf

theorem row_product {A B : ℕ} (hL : 0 < L) (len : L = 2*(2*B+1))
    {U V : ℤ → ℂ} (tests : Tests (circle L hL) A B U V)
    {r s : ℕ} (hr : r < 30) (lo : -2*A ≤ (s:ℤ)-r) (hi : (s:ℤ)-r ≤ 2*A) :
    ∀ i, row U r i * row V s i = row U r 0 * row V s 0 := by
  subst L
  let n := 2*(2*B+1)
  have root : chi n 1 ^ (30*n : ℕ) = 1 := by
    rw [← zpow_natCast, chi_pow hL]
    have z : chi n 0 = 1 := (circle n hL).zero
    rw [← z, chi_primitive hL, sub_zero, Nat.cast_mul, Nat.cast_ofNat, Int.emod_self]
  have alt := rigid_cross 30 B (chi n 1) bar.map U V ((s:ℤ)-r) (by decide)
    (primitive_root (circle n hL)) root (conjugate_zero bar)
    (five_unique U V _ tests.leftMask tests.rightMask)
    (fun d => tests.mixed _ d lo hi) r hr
  have base (i : ℕ) (lt : i < n) :
      row U r i * row V s i = row U r 0 * row V s 0 := by
    have eq := congrArg Complex.normSq (alt i lt)
    rw [show (↑(30*i+r : ℕ):ℤ) + ((s:ℤ)-r) = (↑(30*i+s : ℕ):ℤ) by omega,
      show (r:ℤ) + ((s:ℤ)-r) = s by omega, show bar.map = starRingEnd ℂ from rfl] at eq
    simpa [row, map_mul, map_pow, Complex.normSq_conj] using eq
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < n
    · exact base i small
    rw [show i = n + (i-n) by omega, row_period tests.leftPeriod,
      row_period tests.rightPeriod]
    exact ih _ (by omega)

theorem single_pair {B : ℕ} (hL : 0 < L) (len : L = 2*(2*B+1))
    {U V : ℤ → ℂ} {r : ℕ} (hr : r+2 < 30)
    (perU : Periodic L U) (perV : Periodic L V)
    (supU : ∀ x : ℤ, U x ≠ 0 → x%30 = r)
    (supV : ∀ x : ℤ, V x ≠ 0 → x%30 = (r+2:ℕ))
    (prod : ∀ i, row U r i * row V (r+2) i = row U r 0 * row V (r+2) 0)
    (diag : ∀ d : ℤ, -2*B ≤ d → d ≤ 2*B →
      cross (30*L) (chi L 1) bar.map U U 0 d =
      cross (30*L) (chi L 1) bar.map V V 0 d) :
    ∀ d : ℤ, -2*B ≤ d → d ≤ 2*B → d ≠ 0 →
      cross (30*L) (chi L 1) bar.map U U 0 d = 0 ∧
      cross (30*L) (chi L 1) bar.map V V 0 d = 0 := by
  subst L
  let n := 2*(2*B+1)
  have he (d : ℤ) (lo : -((2*B+1:ℕ):ℤ) < d) (hi : d < ((2*B+1:ℕ):ℤ)) :
      coeff n (row V (r+2)) d = chi n (-2*d) * coeff n (row U r) d := by
    have e := diag d (by omega) (by omega)
    rw [row_diag hL (by omega : r < 30) supU, row_diag hL hr supV] at e
    apply mul_right_cancel₀ (chi_nonzero n (((r+2:ℕ):ℤ)*d))
    have ch (a b : ℤ) : chi n (a+b) = chi n a * chi n b := (circle n hL).add _ _
    rw [mul_comm (chi n _), mul_assoc, ← ch, show -2*d + ((r+2:ℕ):ℤ)*d = r*d by push_cast; ring]
    exact e.symm
  have vanish := single_carry (by omega : 0 < 2*B+1) _ _ _ (row_period perU r)
    (row_period perV (r+2)) (fun _ => Complex.normSq_nonneg _)
    (fun _ => Complex.normSq_nonneg _) prod he
  intro d lo hi ne
  obtain ⟨hl,hh⟩ := vanish d (by omega) (by omega) ne
  rw [row_diag hL (by omega : r < 30) supU, row_diag hL hr supV, hl, hh, zero_mul,
    zero_mul]
  exact ⟨rfl,rfl⟩

/-- In either orientation of the exceptional one-lag case the two
nonconstant phase diagonals vanish. Only support, length and the
original comparison equations are inputs. Empty blocks are allowed. -/
theorem one_lag_vanish {A B : ℕ} (ha : 1 ≤ A) (hL : 0 < L) (len : L = 2*(2*B+1))
    {U V : ℤ → ℂ} (tests : Tests (circle L hL) A B U V)
    (rows : ((∀ x : ℤ, U x ≠ 0 → x%30 = 3) ∧ (∀ x : ℤ, V x ≠ 0 → x%30 = 5)) ∨
      ((∀ x : ℤ, U x ≠ 0 → x%30 = 27) ∧ (∀ x : ℤ, V x ≠ 0 → x%30 = 25))) :
    ∀ d : ℤ, -2*B ≤ d → d ≤ 2*B → d ≠ 0 →
      cross (30*L) (chi L 1) bar.map U U 0 d = 0 ∧
      cross (30*L) (chi L 1) bar.map V V 0 d = 0 := by
  have diag := fun d => tests.matchDiag 0 d (by omega) (by omega)
  rcases rows with ⟨u,v⟩ | ⟨u,v⟩
  · have prod := row_product hL len tests (r := 3) (s := 5) (by decide) (by omega) (by omega)
    exact single_pair hL len (r := 3) (by decide) tests.leftPeriod tests.rightPeriod u v prod diag
  · have prod := row_product hL len tests (r := 27) (s := 25) (by decide) (by omega) (by omega)
    have swap (i : ℕ) : row V 25 i * row U 27 i = row V 25 0 * row U 27 0 := by
      rw [mul_comm, prod, mul_comm]
    have e := single_pair hL len (r := 25) (by decide) tests.rightPeriod tests.leftPeriod v u
      swap (fun d lo hi => (diag d lo hi).symm)
    exact fun d lo hi ne => (e d lo hi ne).symm

end QS.Rigidity
