module

public import CommonOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
  {E : PlaneEquation A.P}

def Marked (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (z : (A.test m n k).S) : Prop :=
  let t := A.clock6 z
  let u := if rev then t 0 else t 1
  let v := if rev then t 5 else t 2
  let r := if rev then t 4 else t 3
  A.Signed E (if rev then -1 else 1) (if rev then 1 else -1)
    (if rev then 4 else 0) (if rev then 5 else 1) z ∧
    (∃ s ∈ uIoo v r, E.d < E.H (K.curve s)) ∧
    K.curve r ∉ K.activeImage A.P ∧ K.curve u ∈ A.I ∧
    Incoming K E.H E.d u (!rev) ∧ K.curve v ∉ A.I ∧ K.curve v ∈ A.P ∧
    Access K E (-1) (K.curve v)

theorem no_negative (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r)
    {s : ℝ} (neg : Access K E (-1) (K.curve s)) : K.curve s ∉ A.I := by
  intro inI
  have pos := arm_end_nonneg (listed_closed A.pin.listed) E A.pin.left
    (only false) (only true) s inI
  obtain ⟨u,hu,le⟩ := ((access_curve.mp neg).and_eventually pos).exists
  exact le.not_gt (by simpa using hu)

theorem marked_test (same : A.I = A.J) {a b : ℝ} (full : FullArc K A.P A.I E a b)
    (both : ∀ r, ArmEnd K E.H E.d A.I r)
    (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k))) :
    ∃ rev, ∃ z : (A.test m n k).S, Marked A E rev z := by
  obtain ⟨rev,bands⟩ := fixed_order same full trim
  obtain ⟨z,hz,i,j,lt,si,sj,ai,aj⟩ :=
    A.both (cell m n k) E (if rev then -1 else 1) (by split <;> norm_num)
  let t := A.clock6 z
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have ord : StrictMono t := fit.order
  have len : t 5 < t 0 + 1 := fit.width
  have lab (i : Fin 6) := labels (listed_closed A.pin.listed) A.pin.left ord len
    (bands z hz) (i := i)
  have li := lab i ai
  have lj := lab j aj
  obtain ⟨on,sp⟩ := (A.pin.universal _ E).1 z hz
  have inactive := sp.excludes lt.ne ai aj
  obtain ⟨a,u,w,p⟩ := A.pin.ends _ _ hz
  rw [← same] at w p
  have au := ord (by decide : (0 : Fin 6) < 1)
  have flat (s) (hs : s ∈ Icc (t 0) (t 1)) : E.H (K.curve s) = E.d := by
    have h := A.pin.left.on_plane ((trim _ hz).1 false s hs)
    rw [E.plane] at h
    exact h
  refine ⟨rev,z,?_⟩
  cases rev <;> simp only [Bool.false_eq_true,↓reduceIte,neg_neg] at li lj si sj
  · have nj : j ≠ 3 := by
      rintro rfl
      rw [side_iff_access] at sj
      exact no_negative only (s := t 3) (by simpa [Model.orient] using! sj) w
    have pair : ∀ i j : Fin 6, i < j → (i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 5) →
        (j ≠ 2 ∧ j ≠ 4 ∧ j ≠ 5) → j ≠ 3 → i = 0 ∧ j = 1 := by decide
    obtain ⟨rfl,rfl⟩ := pair i j lt li lj nj
    have neg : Access K E (-1) (K.curve (t 2)) := by
      rw [side_iff_access] at si
      simpa [Model.orient] using! si
    have off := no_negative only neg
    have vw := ord (by decide : (2 : Fin 6) < 3)
    obtain ⟨q,vq,qw⟩ := exists_between vw
    have wv := ((ord (by decide : (3 : Fin 6) < 5)).trans len).trans
      (add_lt_add_left (ord (by decide : (0 : Fin 6) < 2)) 1)
    refine ⟨⟨hz,lt,si,sj⟩,(both false _ q _ ⟨vq,qw,wv⟩ off w).1,
      inactive 3 (by decide) (by decide),u,?_,off,on 2,neg⟩
    rw [side_iff_access,access_curve] at sj
    refine (sj.and_eventually (lt_mem_nhds au)).mono fun s h => ?_
    have up : E.d < E.H (K.curve s) := by simpa [Model.orient] using h.1
    exact ⟨lt_of_not_ge fun bad => up.ne' (flat s ⟨h.2.le,bad⟩),up⟩
  have ni : i ≠ 2 := by
    rintro rfl
    rw [side_iff_access] at si
    exact no_negative only (s := t 4) (by simpa [Model.orient] using! si) p
  have pair : ∀ i j : Fin 6, i < j → (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 3) →
      (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 3) → i ≠ 2 → i = 4 ∧ j = 5 := by decide
  obtain ⟨rfl,rfl⟩ := pair i j lt li lj ni
  have neg : Access K E (-1) (K.curve (t 5)) := by
    rw [side_iff_access] at sj
    simpa [Model.orient] using! sj
  have off := no_negative only neg
  obtain ⟨q,zq,qd⟩ := exists_between (ord (by decide : (4 : Fin 6) < 5))
  have dz := len.trans (add_lt_add_left (ord (by decide : (0 : Fin 6) < 4)) 1)
  refine ⟨⟨hz,lt,si,sj⟩,(both true _ q _ ⟨zq,qd,dz⟩ off p).1,
    inactive 4 (by decide) (by decide),a,?_,off,on 5,neg⟩
  rw [side_iff_access,access_curve] at si
  refine (si.and_eventually (gt_mem_nhds au)).mono fun s h => ?_
  have up : E.d < E.H (K.curve s) := by simpa [Model.orient] using h.1
  exact ⟨lt_of_not_ge fun bad => up.ne' (flat s ⟨bad,h.2.le⟩),up⟩

end
end Tame.Ray.Box.Common

end
