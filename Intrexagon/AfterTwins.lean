module

public import Intrexagon.TwinOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

structure MoveData (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) : Prop where
  sur : Survey J K p t m
  sp : Split J K p
  dust : Dust J K p m

def CoverMove : Prop :=
  ∀ {J K p t m L l r R}, MoveData J K p t m → ClearArc J K p L t R → L < l → r < R →
    Covered J K p m L l t r R → Inward J K p L l t r R

def ShortMove : Prop :=
  ∀ {J K p t m L l r R a d}, MoveData J K p t m → Secluded J K p L t R → L < l → r < R →
    Short J K p m L a l t d r R → (proj J K p l ≠ proj J K p r ∨ Quiet J K p t (proj J K p l)) →
    Inward J K p L l t r R

def UpperMove : Prop :=
  ∀ {J K p t m L l r R a}, MoveData J K p t m → Stable J K p L t R → L < l → l < t → r < R →
    UpperShort J K p m L a l t r R → Inward J K p L l t r R

structure ThreeCases : Prop where
  cover : CoverMove
  short : ShortMove
  upper : UpperMove

theorem ThreeCases.two (h : ThreeCases) : TwoCutMoves := by
  intro J K p t m v _ sp dust
  have data : MoveData J K p t m := ⟨v,sp,dust⟩
  refine ⟨fun {_ _ _ _} => h.cover data,fun {_ _ _ _ _ _} => h.short data,
    fun {_ _ _ _ _} => h.upper data,?_⟩
  intro L l r R w f b ll lt tr rr x y
  exact Twins.inward ⟨w,v,f,b,ll,lt,tr,rr,x,y⟩ sp dust

end
end Tame.Level

end
