module

public import CommonArc
public import ArcReplacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

structure FullArc (K : Knot) (P I : Set Space) (E : PlaneEquation P) (a b : ℝ) : Prop where
  lt : a < b
  short : b < a+1
  arc : ∀ s ∈ Icc a b, K.curve s ∈ I
  cover : ∀ t, K.curve t ∈ I → ∃ u ∈ Icc a b, K.curve u = K.curve t
  start : ∃ᶠ s in 𝓝 a, E.d < E.H (K.curve s)
  stop : ∃ᶠ s in 𝓝 b, E.d < E.H (K.curve s)

theorem canonical (A : ScaleArray K L) (E : PlaneEquation A.P)
    (both : ∀ r, ArmEnd K E.H E.d A.I r) :
    ∃ a b, FullArc K A.P A.I E a b := by
  obtain ⟨_,_,_,_,_,sg,_⟩ := A.both 0 E 1 one_ne_zero
  rw [side_iff_access,access_curve] at sg
  obtain ⟨x,hx⟩ := sg.exists
  have off : K.curve x ∉ A.I := by
    intro on
    have p := A.pin.left.on_plane on
    rw [E.plane] at p
    change E.H (K.curve x) = E.d at p
    simp [p] at hx
  obtain ⟨a,b,xa,ab,bx,eq,start,stop⟩ :=
    A.pin.left.cuts (listed_closed A.pin.listed) off (both false) (both true)
  refine ⟨a,b,ab,bx.trans (add_lt_add_left xa 1),?_,?_,
    start.mono fun _ h => h.2, stop.mono fun _ h => h.2⟩
  · exact fun s hs => eq.symm ▸ mem_image_of_mem _ hs
  intro t ht
  rw [eq] at ht
  exact ht

end
end Tame.Ray.Box.Common

end
