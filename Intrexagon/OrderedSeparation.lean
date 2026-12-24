module

public import Intrexagon.OpenHalves
public import Intrexagon.ShiftCoordinate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Turn Stack PL Flow Chord Placed Support
noncomputable section

structure Parted (J : Camera) (K : Knot) (p L t R ε : ℝ) (f : ℝ → Strip) : Prop where
  sign : MoveSign (signal J K p) t ε
  split : OpenHalves f L t R
  left : LowerBy (Chord.image J K p) f (Icc L t)
  right : LowerBy (shifted J K p t R ε) f (Icc t R)

variable {J : Camera} {K : Knot} {p L t R ε : ℝ} {m : Mode}
  {f : ℝ → Strip}

theorem OrderedSides.part (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t) (sp : Split J K p)
    (dust : Dust J K p m) :
    ∃ (ε : ℝ) (M : Strip ≃ₜ Strip), Made M ∧ Parted J K p L t R ε (M ∘ Chord.image J K p) := by
  obtain ⟨ε,sig⟩ := v.move_sign
  obtain ⟨F,ap,eq⟩ := h.realize_shift v sig
  obtain ⟨G,g,cut,l,r⟩ := (h.shift_track v sig).split (h.ordered_shift v fail sig)
    (h.shift_misses v fail sig sp dust)
  let u := F.trans G ∘ Chord.image J K p
  have same : EqOn u (G ∘ shifted J K p t R ε) (Icc L R) := fun _ m => congrArg G (eq m)
  have track := h.track v
  have left := l.of_eq (show EqOn (shifted J K p t R ε) (Chord.image J K p) (Icc L t)
    from fun _ m => h.shift_left v m.2)
  refine ⟨ε,F.trans G,ap.trans g,sig,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i mi
    change (u i).1 < 0
    rw [same (track.left (Ico_subset_Icc_self mi))]
    exact cut.below i mi
  · change (u t).1 = 0
    rw [same (show t ∈ Icc L R from ⟨h.lt.le,h.tr.le⟩)]
    exact cut.zero
  · intro j mj
    change 0 < (u j).1
    rw [same (track.right (Ioc_subset_Icc_self mj))]
    exact cut.above j mj
  · obtain ⟨a,c,w⟩ := left
    exact ⟨a,c,fun i mi => (same (track.left mi)).trans (w i mi)⟩
  obtain ⟨a,c,w⟩ := r
  exact ⟨a,c,fun i mi => (same (track.right mi)).trans (w i mi)⟩

theorem Parted.refines (a : Parted J K p L t R ε f) (h : OrderedSides J K p m L t R)
    {i : ℝ} (mi : i ∈ Icc L R) (eq : (f i).2 = (f t).2) :
    proj J K p i = proj J K p t := by
  rcases le_total i t with l|r
  · exact (a.left.fixed (show i ∈ Icc L t from ⟨mi.1,l⟩)).symm.trans
      (eq.trans (a.left.fixed (right_mem_Icc.mpr h.lt.le)))
  apply h.refines a.sign mi ⟨h.lt.le,h.tr.le⟩
  exact (a.right.fixed (show i ∈ Icc t R from ⟨r,mi.2⟩)).symm.trans
    (eq.trans (a.right.fixed (left_mem_Icc.mpr h.tr.le)))

end
end Tame.Level

end
