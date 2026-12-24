module

public import MixedBracket
public import ArcSample

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.MixedEnds
open Set Filter Topology Triangle Mixed
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {E : PlaneEquation A.P} {rev : Bool} {p : Fin 5 → ℝ}
  (mix : MixedEnds A E rev)
include mix

private theorem marker_between {x y : ℝ} (xy : x < y ∧ y < x+1 ∨ y < x ∧ x < y+1)
    (out : K.curve x ∉ A.J) (fin : K.curve y ∈ A.J) :
    ∃ m ∈ uIoo x y, E.d < E.H (K.curve m) := by
  rcases xy with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact (mix.final false x ((x+y)/2) y ⟨by linarith,by linarith,hi⟩ out fin).1
  exact (mix.final true x ((x+y)/2) y ⟨by linarith,by linarith,hi⟩ out fin).1

theorem outside_J {t : ℝ} (neg : Access K E (-1) (K.curve t)) : K.curve t ∉ A.J := by
  have low : ∃ᶠ s in 𝓝 t, E.H (K.curve s) < E.d := by
    simpa [access_curve,neg_sub,sub_pos] using neg
  intro on
  obtain ⟨_,lt,le⟩ := (low.and_eventually (mix.near_J _ on)).exists
  exact lt.not_ge le

theorem signed_five (ord : FiveOrder p) (fin : K.curve (p 2) ∈ A.J)
    (he : K.curve (p 0) ∈ A.P) (hq : K.curve (p 1) ∈ A.P)
    (hg : K.curve (p 3) ∈ A.P) (hp : K.curve (p 4) ∈ A.P)
    (pos : Access K E 1 (K.curve (p 4))) (out : K.curve (p 0) ∉ A.J ∨ K.curve (p 1) ∉ A.J)
    (signs : Access K E (-1) (K.curve (p 1)) ∨ Access K E 1 (K.curve (p 3))) :
    SignedFive K E.H E.d p := by
  have plane (i : Fin 5) : E.H (K.curve (p i)) = E.d := by
    have hf := A.pin.right.on_plane fin
    rw [E.plane] at he hq hf hg hp
    fin_cases i <;> assumption
  have high : ∃ᶠ s in 𝓝 (p 4), E.d < E.H (K.curve s) := by
    simpa [access_curve,sub_pos] using pos
  refine ⟨plane,?_⟩
  have tail := mix.marker_between (ord.pair (by decide : (1:Fin 5)<2)) (fin := fin)
  rcases signs with neg | other
  · obtain ⟨m,hm,h⟩ := tail (mix.outside_J neg)
    refine ⟨m,false,ord.marked hm,h,Or.inl ⟨?_,Or.inr (Or.inr (Or.inr high))⟩⟩
    simpa [access_curve,neg_sub,sub_pos] using neg
  have ready (b) : TestSigns b (E.H ∘ K.curve) E.d p := by
    refine Or.inr (Or.inl ⟨Or.inr ?_,Or.inr high⟩)
    simpa [access_curve,sub_pos] using other
  rcases out with o | o
  · obtain ⟨m,hm,h⟩ := mix.marker_between (ord.pair (by decide : (0:Fin 5)<2)) o fin
    have ne : m ≠ p 1 := by rintro rfl; exact h.ne' (plane 1)
    have loc : m ∈ uIoo (p 0) (p 1) ∨ m ∈ uIoo (p 1) (p 2) := by
      simp only [uIoo_eq_union,mem_union,mem_Ioo] at hm ⊢
      grind
    rcases loc with left|right
    · exact ⟨m,true,ord.before left,h,ready true⟩
    exact ⟨m,false,ord.marked right,h,ready false⟩
  obtain ⟨m,hm,h⟩ := tail o
  exact ⟨m,false,ord.marked hm,h,ready false⟩

end Tame.Ray.Box.MixedEnds

end
