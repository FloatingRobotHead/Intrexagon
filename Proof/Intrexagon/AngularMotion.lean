module

public import Intrexagon.AngularBlock
public import Intrexagon.SoloGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L R : ℝ} {D E V : Set ℝ}
  {A : Pt} {C U : Set Pt}
open Level Graph Engulf
variable {l : ℝ}

theorem Scene.cover_barriers (s : Scene J K t D C p)
    (c : IsCompact E) (n : E.Nonempty)
    (si : SameAngle J K t p i) (fi : front J K p i)
    (w : ∀ j ∈ E, ∃ U, Barrier J K t p C i U ∧ ∀ᶠ x in 𝓝 j, proj J K p x ∈ closure U) :
    ∃ U, Side U (proj J K p t) ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝 j, proj J K p x ∈ closure U) ∧
      ∀ᶠ x in 𝓝 i, proj J K p x ∉ U ∧
        (proj J K p x ∈ closure U → proj J K p x ∈ weak J K p (ordinary J K p)) := by
  let A := fun U => interior (proj J K p ⁻¹' closure U)
  obtain ⟨Z,sub,fin,cov⟩ := c.elim_finite_subcover_image
    (b := {U | Barrier J K t p C i U}) (c := A) (fun _ _ => isOpen_interior) (by
      intro j h
      obtain ⟨U,u,e⟩ := w j h
      exact mem_iUnion₂.mpr ⟨U,u,mem_interior_iff_mem_nhds.mpr e⟩)
  obtain ⟨U,m,_⟩ := mem_iUnion₂.mp (cov n.choose_spec)
  obtain ⟨side,edge⟩ := Barrier.union fin ⟨U,m⟩ (fun _ v => sub v) s.angle si fi
  rw [← center s.neg] at side
  refine ⟨_,side,?_,edge⟩
  intro j mj
  obtain ⟨V,y,a⟩ := mem_iUnion₂.mp (cov mj)
  exact (eventually_iff.mpr (mem_interior_iff_mem_nhds.mp a)).mono fun _ e =>
    closure_mono (subset_sUnion_of_mem y) e

theorem Scene.compact_barrier (s : Scene J K t D C p)
    (c : IsCompact E) (n : E.Nonempty)
    (w : ∀ j ∈ E, Bond J K p t j ∧ Bond J K p j i ∧ ¬ OrdinaryFull J K p j i) :
    ∃ U, Side U (proj J K p t) ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝 j, proj J K p x ∈ closure U) ∧
      ∀ᶠ x in 𝓝 i, proj J K p x ∉ U ∧
        (proj J K p x ∈ closure U → proj J K p x ∈ weak J K p (ordinary J K p)) := by
  have ta (j) (v : j ∈ E) : Bond J K p t i := by
    obtain ⟨a,e,_⟩ := w j v
    exact ⟨a.low,e.high,a.same.trans e.same,a.lt.trans e.lt⟩
  have u := ta _ n.choose_spec
  have si := angle_higher s.world.faithful s.neg u
  refine s.cover_barriers c n si u.high ?_
  intro j v
  obtain ⟨a,d,b⟩ := w j v
  exact s.barrier d b (angle_higher s.world.faithful s.neg a) si
    (factor_negative s.neg a.high a.lt).ne (reciprocal_lt s.neg a.high d.high a.lt d.lt)

def Above (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ i ∈ Icc L R, i ≠ t → proj J K p i = proj J K p t → alt J K p t < alt J K p i

theorem Scene.middle (s : Scene J K t D C p) (h : OrdArc J K p L t R)
    (ll : L < l) (lt : l < t) (tr : t < r) (rr : r < R)
    (u : proj J K p l = proj J K p t) (v : proj J K p r = proj J K p t)
    (a : Above J K p L t R) (w : WeakMiddle J K p .plane L l r R)
    (g : ∀ e ∈ ({l,r} : Set ℝ), ∀ i ∈ Ioo l r, Force J K p e i → Protected J K p e i) :
    Movable J K p L l r R := by
  have f := h.frame ll (lt.trans tr) rr
  have b := (h.prepare s.dust f w).toMiddleData
  have q : (Chord.image J K p r).2 = (Chord.image J K p l).2 := v.trans u.symm
  apply f.movable
  apply b.solo_low q
  intro i mi y d
  apply b.solo_gap q s.dust.sparse mi y d
  intro E c n e
  suffices z : ∀ j ∈ E, Bond J K p t j ∧ Bond J K p j i ∧ ¬ OrdinaryFull J K p j i by
    have res := s.compact_barrier c n z
    rw [← u] at res
    exact res
  intro j mj
  obtain ⟨ex,eq,k⟩ := e j mj
  have ne : j ≠ t := by
    rintro rfl
    exact ex.elim (fun m => lt.not_ge m.2) (fun m => tr.not_ge m.1)
  have rj := f.exterior ex
  have same : proj J K p j = proj J K p t := eq.trans u
  have tj : Bond J K p t j := ⟨h.live _ ⟨h.lt.le,h.tr.le⟩,h.live _ rj,same.symm,a _ rj ne same⟩
  have ji : Bond J K p j i :=
    ⟨tj.high,h.live _ (f.pieces.first mi),eq.trans y.symm,k⟩
  refine ⟨tj,ji,fun full => ?_⟩
  have cut : j ∈ ({l,r}: Set ℝ) → False := fun m =>
    s.unprotected ji tj (g _ m _ mi ⟨ji,full⟩)
  have wing : j ∈ wings L l r R := ex.imp
    (fun m => ⟨m.1,m.2.lt_of_ne (fun e => cut (Or.inl e))⟩)
    (fun m => ⟨m.1.lt_of_ne (fun e => cut (Or.inr e.symm)),m.2⟩)
  have z := h.off _ (f.pieces.first mi)
  have only : OnlyWeak J K p .plane j i := wing.elim ((w i mi).1 j) ((w i mi).2 j)
  exact only (fun m => z (m.1.resolve_right (by rintro ⟨⟩))) ji full

end
end Tame.Angle

end
