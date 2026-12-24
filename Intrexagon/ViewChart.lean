module

public import Intrexagon.SignedDirection
public import Intrexagon.OrderedArc
public import Intrexagon.ArcBox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Set Placed Support Level Turn Stack
noncomputable section

def image (J : Camera) (K : Knot) (p u : ℝ) : Strip := (alt J K p u,proj J K p u)

variable {J : Camera} {K : Knot} {p a c : ℝ}

theorem frame_equiv (h : Faithful J) :
    ∃ A : Space ≃L[ℝ] Strip, ∀ v, A v = (-J.L v,J.X v,J.Y v) := by
  let M : Space →ₗ[ℝ] Strip :=
    (-J.L.toLinearMap).prod (J.X.toLinearMap.prod J.Y.toLinearMap)
  have inj : Function.Injective M := by
    intro x y e
    change (-J.L x,J.X x,J.Y x) = (-J.L y,J.X y,J.Y y) at e
    simp only [Prod.mk.injEq,neg_inj] at e
    exact sub_eq_zero.mp (h (x-y) (by rw [map_sub,e.1,sub_self])
      (by rw [map_sub,e.2.1,sub_self]) (by rw [map_sub,e.2.2,sub_self]))
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp inj
  exact ⟨(LinearEquiv.ofBijective M ⟨inj,onto⟩).toContinuousLinearEquiv,fun _ => rfl⟩

theorem raw_frame (h : Faithful J) (K : Knot) (p : ℝ) :
    ∃ H : Space ≃ₜ Strip, PL.Made H ∧
      ∀ u, H (K.curve u) = (-J.L (ray K p u),J.X (ray K p u),J.Y (ray K p u)) := by
  obtain ⟨A,e⟩ := frame_equiv h
  obtain ⟨F,f⟩ := scale_box (A (K.curve p)) one_pos one_pos
  refine ⟨A.toHomeomorph.trans F,(PL.linear A).made.trans f.appr,fun u => ?_⟩
  change F (A (K.curve u)) = _
  rw [f.form,div_one,inv_one,one_smul]
  change A (K.curve u) - A (K.curve p) = _
  rw [← map_sub,e]
  rfl

theorem chart (h : Faithful J) (ac : a ≤ c)
    (live : ∀ u ∈ Icc a c, front J K p u) :
    ∃ H : Space ≃ₜ Strip, PL.Made H ∧ ∀ u ∈ Icc a c, H (K.curve u) = image J K p u := by
  obtain ⟨A,ha,form⟩ := raw_frame h K p
  let I := Icc a c
  let f (u : I) : Z := (J.X (ray K p u),J.Y (ray K p u))
  let l (u : I) := J.L (ray K p u)
  let z (u : I) := alt J K p u
  have cr : Continuous (fun u : I => ray K p u) :=
    (K.continuous.comp continuous_subtype_val).sub continuous_const
  have cf : Continuous f := (J.X.continuous.comp cr).prodMk (J.Y.continuous.comp cr)
  have cl : Continuous l := J.L.continuous.comp cr
  have pos (u : I) : 0 < l u := live u u.property
  have cz : Continuous z := cl.inv₀ (fun u => (pos u).ne')
  have : Nonempty I := ⟨⟨a,le_rfl,ac⟩⟩
  have d : Vertical.Data f (-l) z := by
    refine ⟨cf,cl.neg,cz,?_⟩
    intro i j _
    exact neg_le_neg_iff.trans (inv_le_inv₀ (pos i) (pos j)).symm
  obtain ⟨H,hh,_,on⟩ := d.approximate
  obtain ⟨i,_,low⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := I)) cz.continuousOn
  obtain ⟨F,hf,e⟩ := sections (fun v => max (z i) v) (fun _ => 0)
    (continuous_const.max continuous_id) continuous_const
    (fun v => lt_of_lt_of_le (inv_pos.mpr (pos i)) (le_max_left _ _))
  refine ⟨(A.trans H).trans F,(ha.trans hh).trans hf,?_⟩
  intro u hu
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,form]
  let s : I := ⟨u,hu⟩
  change F (H ((-l) s,f s)) = _
  rw [on,e]
  change (z s,max (z i) (z s) • f s + 0) = _
  rw [max_eq_right (low (mem_univ s)),add_zero]
  rfl

end
end Tame.Chord

end
