import Upgrade.CyclicChannel
import Upgrade.Minima

/-! Identification of the two presentations of the Weyl family at N = 30L. -/
noncomputable section
namespace QS

open Alternation Weyl Weyl.Channel
open scoped Matrix
variable {L A B : ℕ} {U V : ℤ → ℂ}

lemma root30 (hl : 0 < L) : root (30*L) = (circle L hl).χ 1 := by
  change root _ = chi L 1
  unfold root chi
  push_cast
  rw [mul_one]

theorem family30 (hl : 0 < L) :
    General.family (30*L) A B U V = family (circle L hl) A B U V := by
  have eq (m : ℤ) : General.char (30*L) m = (circle L hl).χ m := by
    rw [← General.char_eq (by omega),root30 hl]
    exact chi_pow hl m
  unfold General.family family General.error error
  simp_rw [eq]

theorem code_general (hl : 0 < L) :
    Code A B L hl U V ↔ General.Correct maskU maskV A B (30*L) U V := by
  unfold Code General.Correct General.C
  rw [family30 hl, root30 hl]
  rfl

/-- In particular, all codes in the two period minimizations have one
decoder that corrects every trace-preserving channel in the stated span,
even on joint states with an arbitrary finite reference. -/
theorem code_channel (hl : 0 < L) (code : Code A B L hl U V) :
    ∃ D : Decoder (Fin (30*L)),
    ∀ (T R : Type) [Fintype T] [Fintype R] [DecidableEq R]
      (K : T → Matrix (Fin (30*L)) (Fin (30*L)) ℂ) (c : T → Label A B → ℂ),
      (∀ t, K t = ∑ i, c t i • General.weylMatrix (by omega) i) →
      (∑ t, (K t)ᴴ * K t) = 1 →
      ∀ ρ : Matrix (R × Bool) (R × Bool) ℂ,
        decode D (fun t => K t * General.encoder (30*L) U V) ρ = ρ :=
  General.channel_identity (by omega) ((code_general hl).mp code)

end QS
end
