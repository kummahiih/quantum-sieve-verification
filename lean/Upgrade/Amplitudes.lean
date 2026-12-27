import Upgrade.Packing
import Upgrade.Interpolation
import Upgrade.Weyl

/-! Turn the signed interpolation rule into physical amplitudes on a cyclic register. -/
noncomputable section
namespace QS
open SupportFourier Alternation
open scoped ComplexConjugate

variable {P Q : ℤ → Prop} {A B N w : ℕ} {a : ℤ} {xs : List ℤ}

/-- Lift any integer site to the selected turn. -/
def rep (a : ℤ) (N : ℕ) (i : ℤ) : ℤ := (i-a)%N+a

lemma rep_add (a : ℤ) (N : ℕ) (i k : ℤ) : rep a N (i+k*N) = rep a N i := by
  unfold rep
  rw [show i+k*N-a = i-a+k*N by ring, Int.add_mul_emod_self_right]

lemma rep_diff (a : ℤ) (N : ℕ) (i : ℤ) : (N : ℤ) ∣ rep a N i - i := by
  refine ⟨-((i-a)/N), ?_⟩
  unfold rep
  rw [mul_neg]
  have := Int.emod_add_mul_ediv (i-a) N
  omega

lemma Placed.no_lag (p : Placed P Q A w a (a+N) xs) (i j : ℤ)
    (hi : rep a N i ∈ xs) (hj : rep a N (i+j) ∈ xs)
    (l : -2*A ≤ j) (r : j ≤ 2*A) : j = 0 := by
  let x := rep a N i
  let y := rep a N (i+j)
  have xl : a ≤ x ∧ x+2*A < a+N := p.bounds _ hi
  have yl : a ≤ y ∧ y+2*A < a+N := p.bounds _ hj
  have dvd : (N : ℤ) ∣ y-x-j := by
    rw [show y-x-j = (y-(i+j)) - (x-i) by ring]
    exact dvd_sub (rep_diff _ _ _) (rep_diff _ _ _)
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)
  have allpairs (u v : ℤ) (hu : u ∈ xs) (hv : v ∈ xs) :
      u = v ∨ 2*A < v-u ∨ 2*A < u-v := by
    have gp := p.gaps
    clear p hi hj
    induction xs with
    | nil => contradiction
    | cons h t ih =>
      have g := List.pairwise_cons.mp gp
      simp only [List.mem_cons] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact .inl (hu.trans hv.symm)
      · exact .inr (.inl (hu.symm ▸ (g.1 _ hv)))
      · exact .inr (.inr (hv.symm ▸ (g.1 _ hu)))
      · exact ih hu hv g.2
  have := allpairs x y hi hj
  omega

/-- Conversion between a finite cyclic sum and a sum over an arbitrary
lifted list, including lists that cross the register origin. -/
lemma sum_placed (p : Placed P Q A w a (a+N) xs)
    (f : ℤ → ℂ) (per : ∀ i, f (i+N) = f i)
    (zero : ∀ i, a ≤ i → i < a+N → i ∉ xs → f i = 0) :
    total N (fun i => f i) = ∑ x ∈ xs.toFinset, f x := by
  rw [Weyl.total_sum, ← Weyl.sum_translate N f per a]
  let g : ℕ → ℤ := fun i => i + a
  have inj : Set.InjOn g ↑(Finset.range N) := by
    intro i _ j _ eq
    unfold g at eq
    omega
  change (∑ i ∈ Finset.range N, f (g i)) = _
  rw [← Finset.sum_image inj]
  symm
  apply Finset.sum_subset
  · intro i hi
    have := p.bounds i (List.mem_toFinset.mp hi)
    exact Finset.mem_image.mpr ⟨(i-a).toNat, Finset.mem_range.mpr (by omega), by unfold g; omega⟩
  · intro i hi off
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have := Finset.mem_range.mp hj
    exact zero _ (by unfold g; omega) (by unfold g; omega) (mt List.mem_toFinset.mpr off)

def amp (xs : List ℤ) (a : ℤ) (N : ℕ) (p : ℤ → ℝ) (i : ℤ) : ℂ :=
  if rep a N i ∈ xs then ↑(Real.sqrt (p (rep a N i))) else 0

lemma amp_period (p : ℤ → ℝ) (i k : ℤ) :
    amp xs a N p (i+k*N) = amp xs a N p i := by simp only [amp, rep_add]

lemma amp_live {p : ℤ → ℝ} {i : ℤ} (h : amp xs a N p i ≠ 0) :
    rep a N i ∈ xs ∧ 0 < p (rep a N i) := by
  unfold amp at h
  split at h
  · refine ⟨by assumption, ?_⟩
    by_contra! hz
    simp [Real.sqrt_eq_zero_of_nonpos hz] at h
  · contradiction

lemma amp_diagonal (hn : 0 < N) (p : Placed P Q A w a (a+N) xs) (m : ℤ → ℝ)
    (pos : ∀ i ∈ xs, 0 ≤ m i) (d : ℤ) :
    cross N (root N) bar.map (amp xs a N m) (amp xs a N m) 0 d =
      ∑ x ∈ xs.toFinset, (m x : ℂ) * (root N ^ x)^d := by
  let f (i : ℤ) := amp xs a N m i * bar.map (amp xs a N m (i+0)) * root N ^ (d*i)
  have per (i : ℤ) : f (i+N) = f i := by
    have step : amp xs a N m (i+N) = amp xs a N m i := by
      simpa using (amp_period (xs := xs) (a := a) (N := N) m i 1)
    have nz := (root_distinct hn).1
    unfold f
    rw [add_zero, add_zero, step, mul_add, zpow_add₀ nz, mul_comm d (N : ℤ),
      zpow_mul _ (N : ℤ), zpow_natCast, root_period hn, one_zpow, mul_one]
  have rep_id (i : ℤ) (lo : a ≤ i) (hi : i < a+N) : rep a N i = i := by
    rw [rep, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have off (i : ℤ) (lo : a ≤ i) (hi : i < a+N) (outside : i ∉ xs) : f i = 0 := by
    simp [f, amp, rep_id i lo hi, outside]
  change total N (fun i => f i) = _
  rw [sum_placed p f per off]
  apply Finset.sum_congr rfl
  intro i hi
  have mem := List.mem_toFinset.mp hi
  have bounds := p.bounds _ mem
  unfold f
  rw [add_zero, amp, rep_id i bounds.1 (by omega), ite_eq_left mem, mul_comm d i, zpow_mul]
  change _ * conj _ * _ = _
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (pos i mem)]

lemma amp_lag (p : Placed P Q A w a (a+N) xs) (m n : ℤ → ℝ)
    (j d : ℤ) (l : -2*A ≤ j) (r : j ≤ 2*A) (nz : j ≠ 0) :
    cross N (root N) bar.map (amp xs a N m) (amp xs a N n) j d = 0 := by
  apply total_zero
  intro i _
  by_cases u : amp xs a N m i = 0
  · rw [u, zero_mul, zero_mul]
  have v : amp xs a N n (i+j) = 0 := by
    by_contra h
    exact nz (p.no_lag i j (amp_live u).1 (amp_live h).1 l r)
  rw [v, bar.zero, mul_zero, zero_mul]

end QS
