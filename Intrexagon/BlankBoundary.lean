module

public import Intrexagon.SquareEscape
public import Intrexagon.ClopenPieces

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {X O : Set Z} {u : Z}

theorem blank (th : Graph.Thin X) (o : O ∈ 𝓝 u) :
    ∃ B : Set Z, IsCompact B ∧ IsConnected B ∧ B ∈ 𝓝 u ∧ B ⊆ O ∧ Disjoint (frontier B) X := by
  obtain ⟨d,p,m⟩ := Metric.mem_nhds_iff.mp o
  obtain ⟨U,V,a,b,c,g,h,k⟩ := th.separate (isClosed_singleton (x := u))
    (isOpen_ball (x := u) (ε := d)).isClosed_compl
    (disjoint_singleton_left.mpr (fun x => x (mem_ball_self p)))
  have mu : u ∈ U := g rfl
  let T := pathComponentIn U u
  have op : IsOpen T := a.pathComponentIn _
  have sub : T ⊆ U := pathComponentIn_subset
  have dis : Disjoint (closure T) V := (c.mono_left sub).closure_left b
  have w : closure T ⊆ ball u d :=
    fun _ z => not_not.mp fun e => disjoint_left.mp dis z (h e)
  have cp := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,isBounded_ball.subset w⟩
  refine ⟨closure T,cp,(isPathConnected_pathComponentIn mu).isConnected.closure,
    mem_of_superset (op.mem_nhds (mem_pathComponentIn_self mu)) subset_closure,w.trans m,?_⟩
  apply disjoint_left.mpr
  intro v x y
  have vf : v ∈ frontier T := frontier_closure_subset x
  exact (k y).elim (fun z => frontier_reached a u vf z) (fun z => disjoint_left.mp dis vf.1 z)

end
end Tame.Engulf

end
