import Upgrade.PrimeUpper
import Upgrade.Examples

/-! The unrestricted 90-level example of §1. Each logical word has
constant amplitude on a single residue class modulo 30. -/
noncomputable section
namespace QS.Unrestricted
open SupportFourier Alternation Weyl
open scoped ComplexConjugate InnerProductSpace

def word (r x : ℤ) : ℂ := if x % 30 = r then factor 3 else 0

lemma periodic (r : ℤ) : General.Period 90 (word r) := by
  intro i k
  unfold word
  rw [show (i+k*↑(90:ℕ))%30=i%30 by omega]

lemma step (r x : ℤ) : word r (x+30) = word r x := by
  unfold word
  rw [show (x+30)%30=x%30 by omega]

lemma character (r s h d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) (nd : d ≠ 0) :
    General.C 90 (word r) (word s) h d = 0 := by
  rw [Primes.cross_series (by decide)]
  apply Primes.cancel (by decide) (by decide : (↑(90:ℕ):ℤ)=3*30) _ _ d (by omega)
  intro x
  dsimp only
  rw [step r x, add_right_comm x 30 h, step s (x+h)]

lemma separated (r s h d : ℤ) (neq : (r+h)%30 ≠ s) :
    General.C 90 (word r) (word s) h d = 0 := by
  apply total_zero
  intro i _
  unfold word
  split
  · split
    · omega
    · rw [map_zero, mul_zero, zero_mul]
  · rw [zero_mul, zero_mul]

lemma unit (r : ℕ) (hr : r < 30) : General.C 90 (word r) (word r) 0 0 = 1 := by
  unfold General.C cross
  simp only [add_zero,zero_mul,zpow_zero,mul_one]
  rw [one_residue 30 3 r _ hr ?_]
  · have e (k : ℕ) : word r ↑(30*k+r:ℕ) = factor 3 := by
      unfold word
      rw [ite_eq_left (by omega)]
    rw [Weyl.total_sum]
    simp only [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact normalized (by decide)
  · intro i _ ne
    have e : word r i = 0 := by unfold word; rw [ite_eq_right (by omega)]
    rw [e,zero_mul]

lemma offdiag (r h d : ℤ) (hl : -14 ≤ h) (hh : h ≤ 14)
    (dl : -2 ≤ d) (dh : d ≤ 2) (ne : h ≠ 0 ∨ d ≠ 0) :
    General.C 90 (word r) (word r) h d = 0 := by
  rcases ne with n|n
  · exact separated r r h d (by omega)
  · exact character r r h d dl dh n

theorem example90 :
    General.Correct (fun _ => True) (fun _ => True) 7 1 90 (word 0) (word 15) := by
  apply (General.valid_iff (by decide) _ _).mp
  refine ⟨periodic _,periodic _,fun _ _ => trivial,fun _ _ => trivial,unit 0 (by decide),?_,?_⟩
  · intro h d hl hh _ _
    exact separated 0 15 h d (by omega)
  · intro h d hl hh dl dh
    by_cases ne : h ≠ 0 ∨ d ≠ 0
    · exact (offdiag 0 h d (by omega) (by omega) (by omega) (by omega) ne).trans
        (offdiag 15 h d (by omega) (by omega) (by omega) (by omega) ne).symm
    · push Not at ne
      obtain ⟨rfl,rfl⟩ := ne
      exact (unit 0 (by decide)).trans (unit 15 (by decide)).symm

theorem orthogonal90 :
    OrthogonalImages (General.family 90 7 1 (word 0) (word 15)) := by
  obtain ⟨_,_,_,_,_,_,recov⟩ := example90
  apply (orthogonal_iff _ ((kl_iff_recovery _).mpr recov)).mpr
  intro i j ne
  change ⟪General.error 90 (word 15) i,General.error 90 (word 15) j⟫_ℂ = 0
  have ⟨hl,hh,dl,dh⟩ := (window_iff _ _).mpr ⟨i,j,rfl,rfl⟩
  have nd : j.a - i.a ≠ 0 ∨ j.b - i.b ≠ 0 := by
    by_contra! h
    exact ne (Label.ext (by omega) (by omega))
  rw [General.error_inner (by decide) _ _ (periodic _) (periodic _),
    offdiag _ _ _ (by omega) (by omega) (by omega) (by omega) nd, mul_zero]

end QS.Unrestricted
