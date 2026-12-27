import Upgrade.Circle
import Upgrade.Weyl

/-! The three orthogonal bands for Theorem 1. The proof uses the actual
complex block rows and allows independent amplitudes in every block. -/

noncomputable section
namespace QS

open scoped InnerProductSpace ComplexConjugate
open SupportPrice SupportFourier

namespace Bands

variable {A B L w : ℕ}

abbrev Blocks (L : ℕ) := EuclideanSpace ℂ (Fin L)

/-- Signed offsets are read on the integer lift, so row −5 includes
the carry at the end of the cyclic register. -/
def row (U : ℤ → ℂ) (r : ℤ) (t : ℕ) : ℂ := U (30*(t : ℤ)+r)

/-- A common modulation translates the centered band to [0,w). -/
def band (L w : ℕ) (f : ℕ → ℂ) (b : Fin w) : Blocks L :=
  WithLp.toLp 2 fun t : Fin L => f t * chi L (30*(b.val : ℤ)*t.val)

/-- Independence follows by restricting to the first w coordinates,
cancelling the nonzero amplitudes and applying Vandermonde. -/
theorem band_independent (hL : 0 < L) (hw : w ≤ L) (f : ℕ → ℂ)
    (nz : ∀ t, t < L → f t ≠ 0) : LinearIndependent ℂ (band L w f) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let z (b : ℕ) := chi L (30*(b : ℤ))
  let p (b : ℕ) := if hb : b < w then c ⟨b,hb⟩ else 0
  have sep (i j : ℕ) (lt : i < j) (h : j < w) : z i ≠ z j := by
    intro eq
    have e := (chi_primitive hL _ _).mp eq.symm
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega
  have kill (d : ℤ) (hd : 0 ≤ d) (hu : d < 0 + w) : moment w z p d = 0 := by
    let t : Fin L := ⟨d.toNat,by omega⟩
    have elem := congrArg (fun v : Blocks L => v t) hc
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at elem
    refine (mul_eq_zero.mp (show f t * moment w z p d = 0 from ?_)).resolve_left (nz _ t.isLt)
    rw [moment, Weyl.total_sum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← elem]
    apply Finset.sum_congr rfl
    intro b _
    have ht : d = (t.val : ℤ) := by dsimp [t]; omega
    have pow : z b ^ d = chi L (30*(b.val : ℤ)*t.val) := by
      rw [ht, zpow_natCast]
      exact frequency (circle L hL) _ _
    rw [pow]
    change f t * (p b * _) = c b * (f t * _)
    have pb : p b = c b := dite_eq_left b.isLt
    rw [pb]
    ring
  have e := vandermonde w z p 0 (fun _ _ => chi_nonzero _ _) sep kill
  intro b
  simpa only [p, dite_eq_left b.isLt] using e b b.isLt

/-- Pairwise orthogonality between groups of independent vectors makes
the entire indexed family independent. The vectors in a group need not
be orthogonal. -/
theorem independent_groups {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → κ → Blocks L) (ind : ∀ i, LinearIndependent ℂ (v i))
    (orth : ∀ i j, i ≠ j → ∀ b c, ⟪v i b, v j c⟫_ℂ = 0) :
    LinearIndependent ℂ (fun p : ι × κ => v p.1 p.2) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let s (i : ι) := ∑ b, c (i,b) • v i b
  rw [Fintype.sum_prod_type] at hc
  have zero : ∑ i, s i = 0 := hc
  rintro ⟨i,b⟩
  suffices hi : s i = 0 from (Fintype.linearIndependent_iff.mp (ind i)) (fun k => c (i,k)) hi b
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have eq : ⟪s i, ∑ j, s j⟫_ℂ = 0 := by rw [zero, inner_zero_right]
  rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at eq
  · exact eq
  · intro j _ ne
    unfold s
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      orth i j ne.symm, mul_zero, Finset.sum_const_zero]

/-- If all contributing pairs start at residue r, translation by r
isolates the block sum. Signed offsets allow arbitrary carries. -/
theorem isolated_pair (hL : 0 < L) (U V : ℤ → ℂ) (pU : Periodic L U) (pV : Periodic L V)
    (r s : ℤ) (onlyRow : ∀ x : ℤ, U x ≠ 0 → V (x+(s-r)) ≠ 0 → x%30 = r%30)
    (zero : ∀ d : ℤ, -2*B ≤ d → d ≤ 2*B →
       cross (30*L) (chi L 1) bar.map U V (s-r) d = 0)
    (b c : Fin (2*B+1)) :
    ⟪band L (2*B+1) (row V s) b, band L (2*B+1) (row U r) c⟫_ℂ = 0 := by
  let d := (c.val : ℤ) - b.val
  let F (x : ℤ) := U x * conj (V (x+(s-r))) * chi L (d*x)
  have periodic (x : ℤ) : F (x+(↑(30*L : ℕ) : ℤ)) = F x := by
    have hu := pU x 1
    have hv := pV (x+(s-r)) 1
    rw [one_mul] at hu hv
    have e : chi L (d * (x + (↑(30*L : ℕ) : ℤ))) = chi L (d*x) := by
      apply (chi_primitive hL _ _).mpr
      exact Int.emod_eq_zero_of_dvd ⟨d, by push_cast; ring⟩
    unfold F
    rw [hu, add_right_comm x _ (s-r), hv, e]
  have sum : total (30*L) (fun n : ℕ => F (n+r)) = 0 := by
    rw [Weyl.total_sum, Weyl.sum_translate _ _ periodic, ← Weyl.total_sum]
    have z := zero d (by unfold d; omega) (by unfold d; omega)
    rw [← z, cross]
    apply total_congr
    intro i _
    rw [chi_pow hL]
    rfl
  have off (x : ℕ) (_ : x < 30*L) (ne : x%30 ≠ 0) : F (x+r) = 0 := by
    by_cases h : U (x+r) = 0
    · simp [F, h]
    have h' : V (x+r+(s-r)) = 0 := by
      by_contra h'
      have := onlyRow _ h h'
      omega
    simp only [F, h', map_zero, mul_zero, zero_mul]
  rw [one_residue 30 L 0 _ (by decide) off, Weyl.total_sum,
    ← Fin.sum_univ_eq_sum_range] at sum
  refine (mul_eq_zero.mp (show chi L (d*r) * _ = 0 from ?_)).resolve_left (chi_nonzero _ _)
  rw [PiLp.inner_apply, Finset.mul_sum, ← sum]
  apply Finset.sum_congr rfl
  intro t _
  have star (x : ℤ) : conj (chi L x) = chi L (-x) := (circle L hL).conj x
  have add (x y : ℤ) : chi L (x+y) = chi L x * chi L y := (circle L hL).add x y
  have ex : d * (30*(t.val : ℤ) + r) =
      d*r + (30*(c.val : ℤ)*t.val + -(30*(b.val : ℤ)*t.val)) := by unfold d; ring
  change chi L (d*r) * ((row U r t * chi L (30*(c.val : ℤ)*t.val)) *
    conj (row V s t * chi L (30*(b.val : ℤ)*t.val))) = F (↑(30*t.val+0 : ℕ)+r)
  unfold F row
  rw [map_mul, star, Nat.add_zero (30*t.val), Nat.cast_mul, Nat.cast_ofNat, ex, add, add,
      show 30*(t.val : ℤ)+r+(s-r) = 30*t.val+s by omega]
  ring

/-- Three independent families with the indicated cross inner products
give the dimension obstruction. -/
theorem three_groups (u v m : Fin w → Blocks L)
    (iu : LinearIndependent ℂ u) (iv : LinearIndependent ℂ v)
    (im : LinearIndependent ℂ m)
    (vu : ∀ b c, ⟪v b, u c⟫_ℂ = 0)
    (mu : ∀ b c, ⟪m b, u c⟫_ℂ = 0)
    (vm : ∀ b c, ⟪v b, m c⟫_ℂ = 0) : 3*w ≤ L := by
  let f : Option Bool → Fin w → Blocks L
    | none => u
    | some false => v
    | some true => m
  have ind : ∀ i, LinearIndependent ℂ (f i) := by
    rintro (_|(_|_))
    · exact iu
    · exact iv
    · exact im
  have orth : ∀ i j, i ≠ j → ∀ b c, ⟪f i b, f j c⟫_ℂ = 0 := by
    rintro (_|(_|_)) (_|(_|_)) ne b c
    · exact (ne rfl).elim
    · exact inner_eq_zero_symm.mp (vu c b)
    · exact inner_eq_zero_symm.mp (mu c b)
    · exact vu b c
    · exact (ne rfl).elim
    · exact vm b c
    · exact mu b c
    · exact inner_eq_zero_symm.mp (vm c b)
    · exact (ne rfl).elim
  have h := (independent_groups f ind orth).fintype_card_le_finrank
  simpa [Blocks] using h

end Bands

open Bands

/-- Full occupancy in Theorem 1 forces three disjoint bands for A ≥ 5.
The two mixed comparisons use lags 2 and −8. The third comparison is
the diagonal equality at lag 10. -/
theorem full_three_lower_bound {L A B : ℕ} {U V : ℤ → ℂ}
    (hL : 0 < L) (hA : 5 ≤ A) (t : Tests (circle L hL) A B U V)
    (u : ∀ x, x%6 = 3 → U x ≠ 0)
    (v : ∀ x, (x%30 = 5 ∨ x%30 = 25) → V x ≠ 0) : 3*(2*B+1) ≤ L := by
  have first := full_lower L B (chi L 1) bar.map U V hL (primitive_root (circle L hL))
    (fun z => by change conj z = 0 ↔ z = 0; simp)
    t.leftMask t.rightMask (u 3 (by decide)) (v 5 (by decide))
    (fun d => t.mixed 2 d (by omega) (by omega))
  have width : 2*B+1 ≤ L := by omega
  apply three_groups (band L (2*B+1) (row U 3)) (band L (2*B+1) (row V 5))
    (band L (2*B+1) (row V (-5)))
  · exact band_independent hL width _ (fun i _ => u _ (by omega))
  · exact band_independent hL width _ (fun i _ => v _ (by omega))
  · exact band_independent hL width _ (fun i _ => v _ (by omega))
  · apply isolated_pair hL U V t.leftPeriod t.rightPeriod
    · intro x ux vy
      have := t.leftMask _ ux
      have := t.rightMask _ vy
      omega
    · intro d lo hi
      exact t.mixed _ d (by omega) (by omega) lo hi
  · apply isolated_pair hL U V t.leftPeriod t.rightPeriod
    · intro x ux vy
      have := t.leftMask _ ux
      have := t.rightMask _ vy
      omega
    · intro d lo hi
      exact t.mixed _ d (by omega) (by omega) lo hi
  · apply isolated_pair hL V V t.rightPeriod t.rightPeriod
    · intro x vx vy
      have := t.rightMask _ vx
      have := t.rightMask _ vy
      omega
    · intro d lo hi
      exact (t.matchDiag 10 d (by omega) (by omega) lo hi).symm.trans
        (three_ten (30*L) (chi L 1) bar.map U
          (fun z => by change conj z = 0 ↔ z = 0; simp) t.leftMask d)
end QS
end
