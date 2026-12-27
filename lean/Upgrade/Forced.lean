import Upgrade.Alternation
import Upgrade.Rigidity
import Upgrade.Weyl

/-!
Rigidity at the optional minimum. Each selected arc is saturated. The
tests themselves rule out additional occupied residues. At the longer
minimum the separated and nonseparated cases need different arguments.
-/
noncomputable section
namespace QS.Forced

open SupportPrice SupportAlternation SupportFourier Weyl Alternation

variable {A B L : ℕ} {U V : ℤ → ℂ}

/-- A saturated alternating lift retains the actual occupied endpoints
and at least one occupied U site in each successive V interval. -/
def Cell (A : ℕ) (k : ℤ) (U V : ℤ → ℂ) (x : ℤ) : Prop :=
  V x ≠ 0 ∧ V (x+k) ≠ 0 ∧ ∃ u, U u ≠ 0 ∧ 2*A < u-x ∧ 2*A < x+k-u

theorem budget {k x z : ℤ} {ys : List ℤ} {w : ℕ}
    (um : ∀ i, U i ≠ 0 → isU i = true) (vm : ∀ i, V i ≠ 0 → isU i = false)
    (step : ∀ a b, V a ≠ 0 → V b ≠ 0 → 4*A < b-a → k ≤ b-a)
    (vx : V x ≠ 0) (vz : V z ≠ 0)
    (occ : ∀ i ∈ ys, U i ≠ 0 ∨ V i ≠ 0)
    (len : ys.length + 1 = 2*w)
    (alt : Alternates isU false (ys ++ [z])) (gaps : Gaps A x (ys ++ [z])) :
    x + k*w ≤ z ∧
    (z = x + k*w → ∀ i : ℕ, i < w → Cell A k U V (x+k*i)) := by
  induction w generalizing x ys with
  | zero => omega
  | succ n ih =>
    cases ys with
    | nil => simp at len; omega
    | cons u us =>
      have uu : U u ≠ 0 := (occ u List.mem_cons_self).resolve_right (fun v => alt.1 (vm _ v))
      have l : 2*A < u-x := gaps.1
      cases us with
      | nil =>
        have r : 2*A < z-u := gaps.2.1
        have := step x z vx vz (by omega)
        simp at len
        obtain rfl : n = 0 := by omega
        rw [Nat.cast_succ, Nat.cast_zero, zero_add, mul_one]
        refine ⟨by omega, ?_⟩
        intro eq i hi
        obtain rfl : i = 0 := by omega
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨vx, eq ▸ vz, u, uu, l, by omega⟩
      | cons y ys =>
        have r : 2*A < y-u := gaps.2.1
        have vy : V y ≠ 0 :=
          (occ y (by simp)).resolve_left fun uy => alt.2.1 ((um _ uy).trans (um _ uu).symm)
        have h := step x y vx vy (by omega)
        have alt' : Alternates isU false (ys ++ [z]) := vm y vy ▸ alt.2.2
        simp only [List.length_cons] at len
        obtain ⟨rest, exactRest⟩ := ih (ys := ys) vy
          (fun i hi => occ i (by simp [hi])) (by omega) alt' gaps.2.2
        rw [Nat.cast_succ, mul_add, mul_one]
        refine ⟨by omega, ?_⟩
        intro eq i hi
        have hy : y = x+k := by omega
        cases i with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, add_zero]
          exact ⟨vx, hy ▸ vy, u, uu, l, by omega⟩
        | succ i =>
          rw [Nat.cast_succ, mul_add, mul_one, show x + (k*i+k) = y + k*i by omega]
          exact exactRest (by omega) i (by omega)

/-- Extend the finite grid by the original word periods. -/
theorem lift_cells {k x : ℤ} {w : ℕ} (hw : 0 < w) (circ : (30:ℤ)*L = k*w)
    (pu : Periodic L U) (pv : Periodic L V)
    (cells : ∀ i : ℕ, i < w → Cell A k U V (x+k*i)) :
    ∀ n : ℤ, Cell A k U V (x+k*n) := by
  intro n
  let i := (n % (w:ℤ)).toNat
  have lo := Int.emod_nonneg n (by omega : (w:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos n (by omega : 0 < (w:ℤ))
  have hi' : (i:ℤ) = n % (w:ℤ) := Int.toNat_of_nonneg lo
  obtain ⟨a,b,u,c,d,e⟩ := cells i (by omega)
  let m := n / (w:ℤ)
  let shift : ℤ := m*(30*L : ℕ)
  have h : (i:ℤ) + (w:ℤ)*m = n := by rw [hi']; exact Int.emod_add_mul_ediv _ _
  have eq : x+k*n = x+k*i+shift := by
    unfold shift
    rw [Nat.cast_mul, Nat.cast_ofNat, circ, ← h]
    ring
  rw [eq]
  refine ⟨?_, ?_, u+shift, ?_, by omega, by omega⟩
  · unfold shift
    rw [pv]
    exact a
  · rw [show x+k*i+shift+k = x+k*i+k+shift by omega]
    unfold shift
    rw [pv]
    exact b
  · unfold shift
    rw [pu]
    exact c

theorem cells_of_selection {k : ℤ} (hL : 0 < L)
    (t : Tests (circle L hL) A B U V)
    (sel : Selection A B (30*L) U V isU)
    (circ : 30*(L:ℤ) = k*(2*B+1:ℕ))
    (step : ∀ a b, V a ≠ 0 → V b ≠ 0 → 4*A < b-a → k ≤ b-a) :
    ∃ x : ℤ, ∀ n : ℤ, Cell A k U V (x+k*n) := by
  obtain ⟨x, ys, vx, occ, _, len, alt, gaps⟩ := sel
  have vz : V (x+(30*L:ℕ)) ≠ 0 := by
    rw [← one_mul (↑(30*L:ℕ):ℤ), t.rightPeriod]
    exact vx
  have h := budget (ys := ys) (w := 2*B+1)
    (fun i hi => by simp [isU, t.leftMask i hi])
    (fun i hi => v_sign (t.rightMask i hi)) step vx vz
    (fun i hi => occ i (by simp [hi])) len alt gaps
  exact ⟨x, lift_cells (by omega) circ t.leftPeriod t.rightPeriod
    (h.2 (by rw [Nat.cast_mul, Nat.cast_ofNat, circ]))⟩

/-- A fixed support offset changes adjacent tested moments by a
common site phase. -/
theorem offset {w k r : ℤ} (hL : 0 < L) (circ : 30*(L:ℤ) = k*w)
    (sup : ∀ x : ℤ, U x ≠ 0 → k ∣ x-r) (d : ℤ) :
    cross (30*L) (chi L 1) bar.map U U 0 (d+w) =
      cross (30*L) (chi L 1) bar.map U U 0 d * chi L (w*r) := by
  unfold cross
  rw [← total_scale]
  apply total_congr
  intro i _
  by_cases zero : U i = 0
  · simp [zero]
  · have eq : chi L (w*i) = chi L (w*r) := by
      rw [chi_primitive hL, circ, ← Int.dvd_iff_emod_eq_zero, ← mul_sub, mul_comm w]
      exact mul_dvd_mul_right (sup i zero) w
    rw [chi_pow hL, chi_pow hL, add_mul, show ∀ a b, chi L (a+b) = chi L a * chi L b
      from (circle L hL).add, eq, ← mul_assoc]

theorem regular {k r s : ℤ} (hL : 0 < L) (ha : A ≤ 14)
    (t : Tests (circle L hL) A B U V) (circ : 30*(L:ℤ) = k*(2*B+1:ℕ))
    (u : ∀ x : ℤ, U x ≠ 0 → k ∣ x-r)
    (v : ∀ x : ℤ, V x ≠ 0 → k ∣ x-s) (ne : ¬ k ∣ r-s) :
    OrthogonalImages (family (circle L hL) A B U V) := by
  let w := 2*B+1
  have apart : chi L (w*r) ≠ chi L (w*s) := by
    intro e
    rw [chi_primitive hL, circ, ← Int.dvd_iff_emod_eq_zero, ← mul_sub, mul_comm (w:ℤ),
      Int.mul_dvd_mul_iff_right (by unfold w; omega : (w:ℤ) ≠ 0)] at e
    exact ne e
  have pair (d : ℤ) (lo : -2*B ≤ d) (hi : d < 0) :
      cross (30*L) (chi L 1) bar.map V V 0 d = 0 ∧
      cross (30*L) (chi L 1) bar.map V V 0 (d+w) = 0 := by
    have low : cross (30*L) (chi L 1) bar.map U U 0 d =
        cross (30*L) (chi L 1) bar.map V V 0 d :=
      t.matchDiag 0 d (by omega) (by omega) lo (by omega)
    have high : cross (30*L) (chi L 1) bar.map U U 0 (d+w) =
        cross (30*L) (chi L 1) bar.map V V 0 (d+w) :=
      t.matchDiag 0 (d+w) (by omega) (by omega) (by unfold w; omega) (by unfold w; omega)
    rw [offset hL circ u, offset hL circ v, low] at high
    have z := (mul_eq_zero.mp (show cross (30*L) (chi L 1) bar.map V V 0 d *
        (chi L (w*r) - chi L (w*s)) = 0 by rw [mul_sub, high, sub_self])).resolve_right
      (sub_ne_zero.mpr apart)
    exact ⟨z, by rw [offset hL circ v, z, zero_mul]⟩
  apply (original_iff_phase _ (fun _ => rfl) ha t).mpr
  intro d lo hi nd
  by_cases neg : d < 0
  · exact (pair d lo neg).1
  · have e := (pair (d-w) (by unfold w; omega) (by unfold w; omega)).2
    rw [sub_add_cancel] at e
    exact e

def Apart (A : ℕ) (U V : ℤ → ℂ) : Prop :=
  ∀ i j, U i ≠ 0 → V j ≠ 0 → 2*A < j-i ∨ 2*A < i-j

/-- If the occupied sets are already separated, the single-turn
criterion works regardless of the period count. Treat the whole
register as one mask period, so uniqueness is vacuous. -/
theorem separated_selection (hL : 0 < L)
    (t : Tests (circle L hL) A B U V) (sep : Apart A U V) :
    Selection A B (30*L) U V isU := by
  let γ := circle L hL
  have eq : γ.χ 1 = root (30*L) := by change chi L 1 = _; simp [root, chi]
  have angular : Angular (30*L*1) (γ.χ 1) bar.map := by
    rw [Nat.mul_one, eq]
    exact angles (30*L) (by omega)
  rw [← Nat.mul_one (30*L)]
  apply select_of_tests (M := 30*L) (L := 1) angular (by omega) (by omega) (by omega)
  · rw [Nat.mul_one]
    exact t.leftPeriod
  · rw [Nat.mul_one]
    exact t.rightPeriod
  · intro i hi
    simp [isU, t.leftMask i hi]
  · exact fun i hi => v_sign (t.rightMask i hi)
  · intro j lo hi x y ux vx _ _
    have := sep x (x+j) ux vx
    omega
  · rw [Nat.mul_one]
    exact t.norm
  · rw [Nat.mul_one]
    exact t.mixed
  · rw [Nat.mul_one]
    exact fun d => t.matchDiag 0 d (by omega) (by omega)

theorem short_apart (hL : 0 < L) (t : Tests (circle L hL) A B U V)
    (short : L < 2*(2*B+1)) : Apart A U V := by
  have sep := five_separation A B L _ bar.map U V short
    (primitive_root (circle L hL)) (conjugate_zero bar) t.leftMask t.rightMask t.mixed
  intro i j ui vj
  by_contra! h
  have e := lift_pair (30*L) (by omega) U V t.leftPeriod t.rightPeriod (j-i)
    (sep (j-i) (by omega) (by omega)) i ui
  rw [show i+(j-i)=j by omega] at e
  contradiction

/-- At the short minimum the selected V row is full. Lag 10
excludes the other V row. Separation then fixes the U offset. -/
theorem short_forced (hL : 0 < L) (ha : 5 ≤ A) (hb : A ≤ 6)
    (len : L = 2*B+1) (t : Tests (circle L hL) A B U V) :
    OrthogonalImages (family (circle L hL) A B U V) := by
  have sep := short_apart hL t (by omega)
  have circ : 30*(L:ℤ) = 30*(2*B+1:ℕ) := by omega
  have step (i j : ℤ) (vi : V i ≠ 0) (vj : V j ≠ 0) (gt : 4*A < j-i) : 30 ≤ j-i := by
    have := t.rightMask _ vi
    have := t.rightMask _ vj
    omega
  obtain ⟨x, cells⟩ := cells_of_selection hL t (separated_selection hL t sep) circ step
  have ten (i : ℤ) (vi : V i ≠ 0) : V (i+10) = 0 := by
    exact lift_pair (30*L) (by omega) V V t.rightPeriod t.rightPeriod 10
      (five_ten B L _ bar.map U V (by omega) (primitive_root (circle L hL))
        (conjugate_zero bar) t.leftMask t.rightMask
        (fun d => t.matchDiag 10 d (by omega) (by omega))) i vi
  have vx : V x ≠ 0 := by simpa using (cells 0).1
  have mask := t.rightMask x vx
  have v (j : ℤ) (vj : V j ≠ 0) : (30:ℤ) ∣ j-x := by
    have m := t.rightMask _ vj
    by_contra no
    by_cases plus : x%30 = 5
    · have e := (cells ((j+10-x)/30)).1
      rw [show x+30*((j+10-x)/30) = j+10 by omega] at e
      exact e (ten _ vj)
    · have e := (cells ((j-10-x)/30)).1
      rw [show x+30*((j-10-x)/30) = j-10 by omega] at e
      exact vj (by simpa using ten _ e)
  have u (i : ℤ) (ui : U i ≠ 0) :
      (30:ℤ) ∣ i - (x + if x%30 = 5 then 16 else 14) := by
    obtain ⟨l,r,_⟩ := cells ((i-x)/30)
    have := sep i _ ui l
    have := sep i _ ui r
    have := t.leftMask i ui
    split <;> omega
  exact regular hL (by omega) t circ u v (by split <;> omega)

/-- The same argument for the separated branch at the longer minimum
uses length-60 grid intervals. The selected U inside each one rules
out every other candidate V in that interval. -/
theorem long_separated (hL : 0 < L) (ha : 13 ≤ A) (hb : A ≤ 14)
    (len : L = 2*(2*B+1)) (t : Tests (circle L hL) A B U V) (sep : Apart A U V) :
    OrthogonalImages (family (circle L hL) A B U V) := by
  have circ : 30*(L:ℤ) = 60*(2*B+1:ℕ) := by omega
  have step (i j : ℤ) (vi : V i ≠ 0) (vj : V j ≠ 0) (gt : 4*A < j-i) : 60 ≤ j-i := by
    have := t.rightMask _ vi
    have := t.rightMask _ vj
    omega
  obtain ⟨x, cells⟩ := cells_of_selection hL t (separated_selection hL t sep) circ step
  have vx : V x ≠ 0 := by simpa using (cells 0).1
  have mask := t.rightMask x vx
  have v (j : ℤ) (vj : V j ≠ 0) : (60:ℤ) ∣ j-x := by
    have m := t.rightMask _ vj
    obtain ⟨_,_,u,uu,l,r⟩ := cells ((j-x)/60)
    have := sep u j uu vj
    have := t.leftMask u uu
    omega
  have u (i : ℤ) (ui : U i ≠ 0) :
      (60:ℤ) ∣ i - (x + if x%30 = 5 then 28 else 32) := by
    obtain ⟨l,r,_⟩ := cells ((i-x)/60)
    have := sep i _ ui l
    have := sep i _ ui r
    have := t.leftMask i ui
    split <;> omega
  exact regular hL hb t circ u v (by split <;> omega)

def sq (U : ℤ → ℂ) (i : ℤ) := Complex.normSq (U i)

def Locked (U V : ℤ → ℂ) (j : ℤ) : Prop :=
  ∀ x y : ℤ, x%30 = y%30 → sq U x * sq V (x+j) = sq U y * sq V (y+j)

/-- Extend the finite alternating crossing row to all integer lifts
after taking squared moduli. -/
theorem locked (hL : 0 < L) (len : L = 2*(2*B+1)) (j : ℤ)
    (pu : Periodic L U) (pv : Periodic L V) (uniq : uniqueCross 30 U V j)
    (zero : ∀ d : ℤ, -2*B ≤ d → d ≤ 2*B →
       cross (30*L) (chi L 1) bar.map U V j d = 0) : Locked U V j := by
  subst L
  let L := 2*(2*B+1)
  have root : chi L 1 ^ (30*L : ℕ) = 1 := by
    rw [← zpow_natCast, chi_pow hL]
    have z : chi L 0 = 1 := (circle L hL).zero
    rw [← z, chi_primitive hL, sub_zero, Nat.cast_mul, Nat.cast_ofNat, Int.emod_self]
  have alt := rigid_cross 30 B (chi L 1) bar.map U V j (by decide)
    (primitive_root (circle L hL)) root (conjugate_zero bar) uniq zero
  have base (x : ℤ) :
      sq U x * sq V (x+j) = sq U (x%30) * sq V (x%30+j) := by
    let m := -(x/(30*(L:ℤ)))
    let n := x%(30*(L:ℤ))
    have lo : 0 ≤ n := Int.emod_nonneg _ (by omega)
    have hi : n < 30*(L:ℤ) := Int.emod_lt_of_pos _ (by omega)
    have eq : n = x + m*(30*L:ℕ) := by
      rw [show (↑(30*L:ℕ):ℤ) = 30*(L:ℤ) by omega]
      unfold m n
      rw [neg_mul]
      exact eq_sub_of_add_eq (Int.emod_add_ediv_mul x (30*(L:ℤ)))
    let r := (x%30).toNat
    let i := (n/30).toNat
    have hr : r < 30 := by unfold r; omega
    have rr : (r:ℤ) = x%30 := by unfold r; omega
    have ni : n%30 = x%30 := by rw [eq, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm m]; ring_nf; omega
    have nr : ((30*i+r : ℕ):ℤ) = n := by unfold i; omega
    have e := congrArg Complex.normSq (alt r hr i (by unfold i; omega))
    rw [nr, eq, show x+m*(30*L:ℕ)+j = x+j+m*(30*L:ℕ) by omega, pu, pv, rr,
      show bar.map = starRingEnd ℂ from rfl] at e
    simpa [sq, map_mul, map_pow, Complex.normSq_conj] using e
  intro x y he
  rw [base x, base y, he]

def Flat (U : ℤ → ℂ) (x : ℤ) : Prop := ∀ i : ℤ, i%30 = x%30 → sq U i = sq U (i+30)

theorem carries (hL : 0 < L) (pv : Periodic L V) (x j : ℤ)
    (ux : U x ≠ 0) (vy : V (x+j) ≠ 0)
    (one : Locked U V j) (two : Locked U V (j+30)) :
    Flat U x ∧ Flat V (x+j) := by
  let a (i : ℕ) := sq U (x+30*i)
  let b (i : ℕ) := sq V (x+30*i+j)
  let c := sq U x * sq V (x+j)
  let d := sq U x * sq V (x+(j+30))
  have cp : 0 < c := mul_pos (Complex.normSq_pos.mpr ux) (Complex.normSq_pos.mpr vy)
  have mass : SupportRigidity.total b L ≠ 0 := by
    have sm (n : ℕ) : SupportRigidity.total b n = ∑ i ∈ Finset.range n, b i := by
      induction n with
      | zero => simp [SupportRigidity.total]
      | succ n ih => rw [SupportRigidity.total, ih, Finset.sum_range_succ]
    rw [sm]
    exact (Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨0, Finset.mem_range.mpr hL,
      by simpa [b,sq] using Complex.normSq_pos.mpr vy⟩).ne'
  have periodic : b L = b 0 := by
    unfold b sq
    rw [show x+30*(L:ℤ)+j=x+j+1*(30*L:ℕ) by omega, pv]
    simp
  have cd := (SupportRigidity.two_carries a b c d L hL periodic cp.ne' mass
    (fun i _ => one (x+30*i) x (by omega)) (fun i _ => by
      unfold a b
      rw [show x+30*((i+1:ℕ):ℤ)+j=x+30*i+(j+30) by omega]
      exact two _ x (by omega))).1
  have same (i : ℤ) (hi : i%30 = x%30) : sq V (i+j) = sq V (i+j+30) := by
    have p : sq U i * sq V (i+j) = c := one _ _ hi
    have q : sq U i * sq V (i+j+30) = d := by
      rw [add_assoc]
      exact two _ _ hi
    have nz : sq U i ≠ 0 := fun e => cp.ne (by rw [← p, e, zero_mul])
    exact mul_left_cancel₀ nz (p.trans (cd.trans q.symm))
  constructor
  · intro i hi
    have p : sq U i * sq V (i+j) = c := one _ _ hi
    have q : sq U (i+30) * sq V (i+j) = c := by
      rw [same i hi, show i+j+30 = i+30+j by omega]
      exact one _ _ (by omega)
    have nz : sq V (i+j) ≠ 0 := fun e => cp.ne (by rw [← p, e, mul_zero])
    exact mul_right_cancel₀ nz (p.trans q.symm)
  · intro i hi
    simpa using same (i-j) (by omega)

theorem flat_orthogonal (hL : 0 < L) (ha : A ≤ 14) (len : L = 2*(2*B+1))
    (t : Tests (circle L hL) A B U V) (flat : ∀ i, sq V i = sq V (i+30)) :
    OrthogonalImages (family (circle L hL) A B U V) := by
  apply (original_iff_phase _ (fun _ => rfl) ha t).mpr
  intro d lo hi ne
  let f (i : ℤ) := (sq V i : ℂ) * chi L (d*i)
  have periodic (i : ℤ) : f (i+(30*L:ℕ)) = f i := by
    have e : chi L (d*(i+(30*L:ℕ))) = chi L (d*i) := by
      rw [chi_primitive hL, ← Int.dvd_iff_emod_eq_zero, mul_add, add_sub_cancel_left,
        Nat.cast_mul, Nat.cast_ofNat]
      exact Int.dvd_mul_left _ _
    unfold f sq
    rw [e, ← one_mul (↑(30*L:ℕ):ℤ), t.rightPeriod]
  have ratio : chi L (d*30) ≠ 1 := by
    intro e
    have z : chi L 0 = 1 := (circle L hL).zero
    rw [← z, chi_primitive hL, sub_zero, ← Int.dvd_iff_emod_eq_zero, mul_comm d,
      Int.mul_dvd_mul_iff_left (by decide : (30:ℤ) ≠ 0)] at e
    exact ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by omega))
  have h := sum_translate (30*L) f periodic 30
  have shift (i : ℤ) : f (i+30) = f i * chi L (d*30) := by
    unfold f
    rw [← flat i, mul_add, show ∀ a b, chi L (a+b) = chi L a * chi L b from (circle L hL).add,
      mul_assoc]
  simp only [shift, ← Finset.sum_mul] at h
  have zero := (mul_eq_zero.mp (show (∑ i ∈ Finset.range (30*L), f i) * (chi L (d*30)-1) = 0 by
    rw [mul_sub, h, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr ratio)
  change cross (30*L) (chi L 1) bar.map V V 0 d = 0
  rw [cross, Weyl.total_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) zero
  intro i _
  rw [add_zero, show bar.map = starRingEnd ℂ from rfl, Complex.mul_conj, chi_pow hL]
  rfl

theorem mixed_locked (hL : 0 < L) (len : L = 2*(2*B+1))
    (t : Tests (circle L hL) A B U V) (j : ℤ)
    (lo : -2*A ≤ j) (hi : j ≤ 2*A) : Locked U V j :=
  locked hL len j t.leftPeriod t.rightPeriod
    (five_unique U V j t.leftMask t.rightMask) (fun d => t.mixed j d lo hi)

theorem self_locked (hL : 0 < L) (len : L = 2*(2*B+1)) (ha : 13 ≤ A)
    (t : Tests (circle L hL) A B U V) (j : ℤ)
    (lag : j = 10 ∨ j = -20 ∨ j = -10 ∨ j = 20) : Locked V V j := by
  apply locked hL len j t.rightPeriod t.rightPeriod
  · intro i k vi vi' vk vk'
    have ires := (SupportRigidity.isolated_lags j i lag).2
      (t.rightMask i vi) (t.rightMask (i+j) vi')
    have kres := (SupportRigidity.isolated_lags j k lag).2
      (t.rightMask k vk) (t.rightMask (k+j) vk')
    omega
  · intro d lo hi
    exact (SupportGram.off_shift _ _ _ U V bar.zero t.leftMask t.rightMask j d
      (by omega) (by omega) (by omega) (t.matchDiag j d (by omega) (by omega) lo hi)).2

/-- An occupied crossing fills the target residue. -/
theorem full_target {x y : ℤ} (ux : U x ≠ 0) (vy : V y ≠ 0) (p : Locked U V (y-x)) :
    ∀ z, z%30 = y%30 → V z ≠ 0 := by
  intro z hz vz
  have e := p x (z-(y-x)) (by omega)
  rw [show x+(y-x) = y by omega, sub_add_cancel] at e
  have pos : 0 < sq U x * sq V y := mul_pos
    (Complex.normSq_pos.mpr ux) (Complex.normSq_pos.mpr vy)
  rw [e] at pos
  simp [sq, vz] at pos

/-- The nonseparated branch. A second occupied V row supplies two
carries. Otherwise a nonexceptional U row does. If neither exists,
the only active residues are the exceptional one-lag pair. -/
theorem long_crossing (hL : 0 < L) (ha : 13 ≤ A) (hb : A ≤ 14)
    (len : L = 2*(2*B+1)) (t : Tests (circle L hL) A B U V) (near : ¬ Apart A U V) :
    OrthogonalImages (family (circle L hL) A B U V) := by
  unfold Apart at near
  push Not at near
  obtain ⟨x,y,ux,vy,lo,hi⟩ := near
  have full := full_target ux vy (mixed_locked hL len t (y-x) (by omega) (by omega))
  have my := t.rightMask y vy
  by_cases other : ∃ z, V z ≠ 0 ∧ z%30 ≠ y%30
  · obtain ⟨z,vz,diff⟩ := other
    have mz := t.rightMask z vz
    let j : ℤ := if z%30 = 5 then -10 else -20
    have lag : j = -10 ∨ j = -20 := by unfold j; split <;> simp
    have aim : (z+j)%30 = y%30 := by unfold j; split <;> omega
    obtain ⟨fz, fy⟩ := carries hL t.rightPeriod z j vz (full _ aim)
      (self_locked hL len ha t j (by omega)) (self_locked hL len ha t (j+30) (by omega))
    apply flat_orthogonal hL hb len t
    intro i
    by_cases hz : i%30 = z%30
    · exact fz i hz
    by_cases hy : i%30 = y%30
    · exact fy i (hy.trans aim.symm)
    have a : V i = 0 := by
      by_contra e
      have := t.rightMask i e
      omega
    have b : V (i+30) = 0 := by
      by_contra e
      have := t.rightMask (i+30) e
      omega
    simp [sq, a, b]
  · have sole (i : ℤ) (vi : V i ≠ 0) : i%30 = y%30 := by
      by_contra neq
      exact other ⟨i,vi,neq⟩
    let r : ℤ := if y%30 = 5 then 3 else 27
    by_cases exceptional : ∀ i, U i ≠ 0 → i%30 = r
    · have rows : ((∀ i : ℤ, U i ≠ 0 → i%30 = 3) ∧ (∀ i : ℤ, V i ≠ 0 → i%30 = 5)) ∨
          ((∀ i : ℤ, U i ≠ 0 → i%30 = 27) ∧ (∀ i : ℤ, V i ≠ 0 → i%30 = 25)) := by
        rcases my with m|m
        · exact .inl ⟨by simpa [r,m] using exceptional, fun i e => (sole i e).trans m⟩
        · exact .inr ⟨by simpa [r,m] using exceptional, fun i e => (sole i e).trans m⟩
      apply (original_iff_phase _ (fun _ => rfl) hb t).mpr
      exact fun d a b ne => (Rigidity.one_lag_vanish (by omega) hL len t rows d a b ne).2
    · push Not at exceptional
      obtain ⟨z,uz,neq⟩ := exceptional
      have mz := t.leftMask z uz
      let j : ℤ := (if y%30 = 5 then 5 else -5) - z%30
      have aim : (z+j)%30 = y%30 := by unfold j; split <;> omega
      have lag : -26 ≤ j ∧ j ≤ -4 := by
        unfold r at neq
        unfold j
        split <;> split at neq <;> omega
      have fy := (carries hL t.rightPeriod z j uz (full _ aim)
        (mixed_locked hL len t j (by omega) (by omega))
        (mixed_locked hL len t (j+30) (by omega) (by omega))).2
      apply flat_orthogonal hL hb len t
      intro i
      by_cases hy : i%30 = y%30
      · exact fy i (hy.trans aim.symm)
      have a : V i = 0 := by by_contra e; exact hy (sole i e)
      have b : V (i+30) = 0 := by by_contra e; have := sole (i+30) e; omega
      simp [sq, a, b]

/-- Theorem 8, forced orthogonality at both longer radii. -/
theorem long_forced (hL : 0 < L) (ha : 13 ≤ A) (hb : A ≤ 14)
    (len : L = 2*(2*B+1)) (t : Tests (circle L hL) A B U V) :
    OrthogonalImages (family (circle L hL) A B U V) := by
  by_cases sep : Apart A U V
  · exact long_separated hL ha hb len t sep
  · exact long_crossing hL ha hb len t sep

end QS.Forced
