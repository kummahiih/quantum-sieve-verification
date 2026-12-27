import LatticeFiltration.QuantumSieve
import Upgrade.Minima
import Upgrade.Rigidity

/-! Opening example. The DFT below is unnormalized, so a nonzero
coefficient carries a factor of L. -/
noncomputable section
namespace QS.Opening
open SupportPrice SupportFourier Full Rigidity
variable {L A : ℕ}

def uniform (x : ℤ) : ℂ := if x % 6 = 3 then 1 else 0

lemma live (x : ℤ) : uniform x ≠ 0 ↔ x%6 = 3 := by simp [uniform]

lemma step (x : ℤ) : uniform (x+6) = uniform x := by simp [uniform]

lemma step30 (x : ℤ) : uniform (x+30) = uniform x := by
  unfold uniform
  rw [show (x+30)%6 = x%6 by omega]

lemma periodic : Periodic L uniform := by
  intro x k
  unfold uniform
  rw [show (x+k*(↑(30*L : ℕ) : ℤ)) = x+k*(L:ℤ)*30 by push_cast; ring]
  rw [show (x+k*(L:ℤ)*30)%6 = x%6 by omega]

theorem uniform_code (hl : 6 ≤ L) (ha : A ≤ 2) :
    ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧
      Code A 1 L (by omega) (scaled u uniform) (scaled v (tone A 1 L)) ∧
      Weyl.OrthogonalImages (Weyl.family (circle L (by omega)) A 1
        (scaled u uniform) (scaled v (tone A 1 L))) := by
  have pos : 0 < L := by omega
  suffices self : ∀ h d : ℤ, -2*A ≤ h → h ≤ 2*A → -2 ≤ d → d ≤ 2 →
      (h ≠ 0 ∨ d ≠ 0) → Weyl.C (circle L pos) uniform uniform h d = 0 by
    obtain ⟨u,v,nu,nv,t,o⟩ := build (B:=1) pos (by omega : A ≤ 14)
      (by omega) (by omega) periodic live step30 (by simpa using self)
    exact ⟨u,v,nu,nv,(code_iff pos).mpr t,o⟩
  intro h d l r lo hi off
  by_cases hd : d = 0
  · apply total_zero
    intro x _
    by_cases hx : uniform x = 0
    · rw [hx, zero_mul, zero_mul]
    have hy : uniform (x+h) = 0 := by
      by_contra ne
      have := (live _).mp ne
      have := (live _).mp hx
      omega
    rw [hy, bar.zero, mul_zero, zero_mul]
  · apply cancel pos periodic periodic h d 30 _ (gap pos d (by omega) (by omega) hd)
    intro x
    unfold term
    rw [add_right_comm x 30 h, step30, step30, mul_add, mul_comm d 30, add_chi pos]
    ring

/-- At lag six a normalized uniform first word has moment one and the
second mask forces moment zero, regardless of its amplitudes. -/
theorem obstruction (hl : 0 < L) (ha : 3 ≤ A) (B : ℕ) (u : ℂ) (V : ℤ → ℂ) :
    ¬ Code A B L hl (scaled u uniform) V := by
  intro c
  have t := (code_iff hl).mp c
  have zero : Weyl.C (circle L hl) V V 6 0 = 0 := by
    apply total_zero
    intro x _
    by_cases hx : V x = 0
    · rw [hx, zero_mul, zero_mul]
    have hy : V (x+6) = 0 := by
      by_contra ne
      have := t.rightMask _ ne
      have := t.rightMask _ hx
      omega
    rw [hy, bar.zero, mul_zero, zero_mul]
  have e := t.matchDiag 6 0 (by omega) (by omega) (by omega) (by omega)
  change _ = Weyl.C (circle L hl) V V 6 0 at e
  rw [zero] at e
  have n := t.norm
  simp only [cross,scaled,step, add_zero] at n e
  exact one_ne_zero (n.symm.trans e)

/-- Phase received in bin k for the input term at residue r. -/
def coefficient (L : ℕ) (j r b k : ℤ) : ℂ :=
  ∑ t ∈ Finset.range L,
    mode L (3*j*t) * chi L (b*(30*t+r)) * mode L (-k*t)

theorem bin_formula (hl : 0 < L) (j r b k : ℤ) :
    coefficient L j r b k =
      if (3*j+b+1)%L = (k+1)%L then (L:ℂ)*chi L (b*r) else 0 := by
  let m := 3*j+b-k
  have e : coefficient L j r b k =
      (∑ t ∈ Finset.range L, mode L m ^ t) * chi L (b*r) := by
    rw [coefficient, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [← mode_pow hl]
    unfold mode m
    rw [← add_chi hl, ← add_chi hl, ← add_chi hl]
    congr 1
    ring
  rw [e]
  have eq : (3*j+b+1)%L = (k+1)%L ↔ mode L m = 1 := by
    rw [mode_one hl, Int.dvd_iff_emod_eq_zero]
    have h : m = (3*j+b+1)-(k+1) := by unfold m; ring
    rw [h,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  simp only [eq]
  split
  · rename_i h
    simp [h]
  · rename_i h
    have root : mode L m ^ L = 1 := by
      rw [← mode_pow hl, mode_one hl]
      exact Int.dvd_mul_left _ _
    have zero := (mul_eq_zero.mp ((geom_sum_mul _ _).trans (sub_eq_zero.mpr root))).resolve_right
      (sub_ne_zero.mpr h)
    rw [zero,zero_mul]

/-- A nonzero output coefficient locates the error labels uniquely,
including when b is negative and the Fourier bin wraps. -/
theorem distinguish {j j' a a' b b' r r' k : ℤ} (size : 6 ≤ L)
    (hr : QuantumSieve.site j r) (hr' : QuantumSieve.site j' r')
    (ha : QuantumSieve.small a) (ha' : QuantumSieve.small a')
    (hb : QuantumSieve.small b) (hb' : QuantumSieve.small b')
    (f : coefficient L j r b k ≠ 0) (g : coefficient L j' r' b' k ≠ 0)
    (pos : r+a = r'+a') :
    j = j' ∧ r = r' ∧ a = a' ∧ b = b' := by
  have e (i s c : ℤ) (nz : coefficient L i s c k ≠ 0) :
      QuantumSieve.bin L i c = (k+1)%L := by
    rw [bin_formula (by omega)] at nz
    by_contra h
    exact nz (ite_eq_right h)
  exact QuantumSieve.separated (L:=L) (by omega) hr hr' ha ha' hb hb'
    ((e _ _ _ f).trans (e _ _ _ g).symm) pos

end QS.Opening
end
