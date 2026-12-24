module

public import PairLoop
public import PolygonKnot
public import WindingTransfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set
noncomputable section

def triangle : Fin 3 → Space := ![!₂[0,0,0], !₂[0,1,0], !₂[0,0,1]]

private theorem triangle_embedding : Function.Injective (polygonMap triangle) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  have a := congrArg (fun v : Space => v 1) e
  have b := congrArg (fun v : Space => v 2) e
  obtain ⟨s,hs⟩ := s
  obtain ⟨t,ht⟩ := t
  simp only [mem_Ico] at hs ht
  fin_cases i <;> fin_cases j <;>
    norm_num [polygonMap,edge,triangle,Fin.reduceFinMk,Fin.reduceAdd] at a b
  all_goals
    first
    | exact Prod.ext rfl (Subtype.ext (by linarith only [a,b]))
    | exfalso
      linarith only [hs.1,hs.2,ht.1,ht.2,a,b]

private theorem triangle_unknot : IsUnknot (range (polygonMap triangle)) := by
  obtain ⟨K,e,_⟩ := polygon_knot (n := 0) triangle triangle_embedding
  have zero : ∀ t, K.curve t 0 = 0 := by
    intro t
    obtain ⟨⟨i,s⟩,h⟩ := (show K.curve t ∈ range (polygonMap triangle) by rw [← e]; exact mem_range_self t)
    rw [← h]
    have flat : ∀ j, triangle j 0 = 0 := by intro j; fin_cases j <;> rfl
    simp [polygonMap,edge,flat]
  rw [← e]
  apply PairArc.projected_loop _ K.continuous K.periodic
  intro x hx y hy eq
  apply K.embedded hx hy
  ext i
  fin_cases i
  · exact (zero x).trans (zero y).symm
  · exact congrArg Complex.re eq
  · exact congrArg Complex.im eq

theorem round_triangle :
    ∃ v : Fin 3 → Space, Function.Injective (polygonMap v) ∧
      AmbientIsotopic roundCircle (range (polygonMap v)) :=
  ⟨triangle,triangle_embedding,AmbientIsotopic.symm triangle_unknot⟩

theorem HomeomorphicCircle.tame {K : Knot} (h : HomeomorphicCircle (range K.curve)) : IsTame K := by
  obtain ⟨H,e⟩ := h
  obtain ⟨v,inj,G,_,_,_,im⟩ := round_triangle
  refine ⟨0,v,H.trans (G 1),inj,?_⟩
  rw [← im,← e,image_image]
  rfl

end
end Tame

end
