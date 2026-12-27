import Upgrade.Frequencies
import Upgrade.Rational

/-! No rational amplitude ratios for the second word at saturation. -/
noncomputable section
namespace QS.Bands

open SupportPrice
open scoped ComplexConjugate

/-- The two consecutive-block ratios differ by a nonreal cube root
of unity, independent of the common modulation. -/
theorem nonrational {L A B : ℕ} {U V : ℤ → ℂ}
    (hL : 0 < L) (hA : 10 ≤ A) (sat : L = 3*(2*B+1))
    (t : Tests (circle L hL) A B U V)
    (u : ∀ x, x%6 = 3 → U x ≠ 0)
    (v : ∀ x, (x%30 = 5 ∨ x%30 = 25) → V x ≠ 0) :
    ¬ Full.RationalRatios V := by
  intro rational
  obtain ⟨k,f,g,order,_,hb,hc⟩ := frequencies hL hA sat t u v
  have real (x m : ℤ) (nz : V x ≠ 0) (e : V (x+30) = tone L m * V x) :
      conj (tone L m) = tone L m := by
    obtain ⟨q,hq⟩ := rational (x+30) x nz
    rw [e,mul_div_cancel_right₀ _ nz] at hq
    rw [hq,map_ratCast]
  have rb := real 5 _ (v _ (by decide)) (hb 5 (by decide))
  have rc := real 25 _ (v _ (by decide)) (hc 25 (by decide))
  have rg : conj (tone L (g-f)) = tone L (g-f) := by
    apply mul_left_cancel₀ (chi_nonzero L (30*(k+f)))
    change tone L (k+f) * _ = tone L (k+f) * _
    conv_lhs => lhs; rw [← rb]
    rw [← map_mul, ← tone_add hL, show k+f+(g-f) = k+g by ring,rc]
  unfold tone at rg
  rw [Full.conj_chi hL, chi_primitive hL, ← Int.dvd_iff_emod_eq_zero,
      show -(30*(g-f))-30*(g-f) = 30*(2*(f-g)) by ring,
      Int.mul_dvd_mul_iff_left (by decide)] at rg
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs rg (by omega)
  omega

end QS.Bands
end
