import Upgrade.Channel
import Upgrade.General

/-! Channel identity for the actual cyclic Weyl matrices. -/
noncomputable section
namespace QS.General
open Weyl Weyl.Channel
open scoped Matrix ComplexConjugate

variable {N A B : ℕ} {P Q : ℤ → Prop} {U V : ℤ → ℂ}

/-- The two columns of the encoding isometry. -/
def encoder (N : ℕ) (U V : ℤ → ℂ) : Matrix (Fin N) Bool ℂ :=
  Matrix.of fun j k => if k then V j.val else U j.val

lemma encoder_entry (N : ℕ) (U V : ℤ → ℂ) (a b : Bool) :
    ((encoder N U V)ᴴ * encoder N U V) a b =
      C N (if b then V else U) (if a then V else U) 0 0 := by
  unfold C SupportFourier.cross
  rw [total_sum, ← Fin.sum_univ_eq_sum_range,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases a <;> cases b <;> simp [encoder,mul_comm]

lemma encoder_isometry (hn : 0 < N) (h : Correct P Q A B N U V) :
    (encoder N U V)ᴴ * encoder N U V = 1 := by
  have mixed : C N U V 0 0 = 0 :=
    ((valid_iff hn _ _).mpr h).mixed 0 0 (by omega) (by omega) (by omega) (by omega)
  have rev : C N V U 0 0 = 0 := by
    have e := congrArg (starRingEnd ℂ) mixed
    unfold C SupportFourier.cross at e ⊢
    rw [total_sum] at e ⊢
    simpa [map_sum,mul_comm] using e
  obtain ⟨_,_,_,_,nu,nv,_⟩ := h
  ext a b
  rw [encoder_entry]
  cases a <;> cases b <;> simp [nu,nv,mixed,rev]

def residue (hn : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by have := Int.emod_lt_of_pos x (show (0:ℤ) < N by omega); omega⟩

lemma period_value (hn : 0 < N) (p : Period N U) (x : ℤ) : U (residue hn x).val = U x := by
  have e : ((residue hn x).val : ℤ) = x % N :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [e,Int.emod_def, sub_eq_add_neg, mul_comm, ← neg_mul, p]

/-- Matrix X^a Z^b in the physical computational basis. -/
def weylMatrix (hn : 0 < N) (i : Label A B) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun y z => if z = residue hn (y.val-i.a)
    then char N (i.b * (y.val-i.a)) else 0

lemma weyl_entry (hn : 0 < N) (pu : Period N U) (pv : Period N V)
    (i : Label A B) (k : Bool) (j : Fin N) :
    family N A B U V (i,k) j = (weylMatrix hn i * encoder N U V) j k := by
  rw [Matrix.mul_apply]
  cases k <;> simp [family,error,weylMatrix,encoder,period_value hn pu,
    period_value hn pv,mul_comm]

/-- Every solution of the paper's cyclic comparison conditions admits
one decoder for all trace-preserving channels with Kraus operators in
the Weyl span, including on inputs entangled with any finite reference. -/
theorem channel_identity (hn : 0 < N) (h : Correct P Q A B N U V) :
    ∃ D : Decoder (Fin N),
    ∀ (T R : Type) [Fintype T] [Fintype R] [DecidableEq R]
      (K : T → Matrix (Fin N) (Fin N) ℂ) (c : T → Label A B → ℂ),
      (∀ t, K t = ∑ i, c t i • weylMatrix hn i) →
      (∑ t, (K t)ᴴ * K t) = 1 →
      ∀ ρ : Matrix (R × Bool) (R × Bool) ℂ,
        decode D (fun t => K t * encoder N U V) ρ = ρ := by
  have hu := encoder_isometry hn h
  obtain ⟨pu,pv,_,_,_,_,recov⟩ := h
  exact physical_recovery recov _ hu _ (weyl_entry hn pu pv)

end QS.General
