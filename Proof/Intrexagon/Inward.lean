module

public import Intrexagon.MadeBump
public import Intrexagon.PlanarSlide
public import Intrexagon.ClopenPieces
public import Intrexagon.Buffer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

variable {U V T H : Set Z} {u v : Z} {r : ℝ}

theorem safe_region (t : Graph.Thin T) (o : U ∈ 𝓝 u) :
    ∃ V, IsOpen V ∧ u ∈ V ∧ closure V ⊆ U ∧ ∀ x ∈ T, x ∈ closure V → x ∈ V := by
  obtain ⟨A,B,a,b,d,m,n,p⟩ := t.separate (isClosed_singleton (x := u)) isOpen_interior.isClosed_compl
    (disjoint_singleton_left.mpr (not_not.mpr (mem_interior_iff_mem_nhds.mpr o)))
  have f := closure_minimal (show A ⊆ Bᶜ from fun _ w => disjoint_left.mp d w) b.isClosed_compl
  exact ⟨A,a,m (mem_singleton _),fun _ x => interior_subset (not_not.mp (fun e => f x (n e))),
    fun _ y x => (p y).resolve_right (f x)⟩

theorem direction (c : Convex ℝ H) (k : (interior H).Nonempty) (m : u ∈ H) :
    ∃ v, ‖v‖ < 1/2 ∧ u+v ∈ interior H := by
  have cl : u ∈ closure (interior H) := by
    rw [c.closure_interior_eq_closure_of_nonempty_interior k]
    exact subset_closure m
  obtain ⟨p,l,h⟩ := Metric.mem_closure_iff.mp cl _ (by norm_num : (0:ℝ) < 1/2)
  exact ⟨p-u,by rwa [← dist_eq_norm,dist_comm],by rwa [add_sub_cancel]⟩

theorem inward (o : IsOpen U) (v0 : ‖v‖ < 1/2) :
    ∃ G : Z ≃ₜ Z, PL.Made G ∧ (∀ x ∉ U, G x = x) ∧
      ∀ x ∈ U, G x = x + buffer Uᶜ x • v ∧ buffer Uᶜ x ∈ Ioc (0:ℝ) 1 := by
  have bd (x) : buffer Uᶜ x ∈ Icc (0:ℝ) 1 := ⟨buffer_nn _ _,buffer_le _ _⟩
  obtain ⟨G,a,e⟩ := PL.move_along (buffer_lip Uᶜ) zero_lt_one bd v (by linarith)
  refine ⟨G,a,fun x n => ?_,fun x h => ⟨by simpa using e x,?_,buffer_le _ _⟩⟩
  · simp [e,buffer_eq (show x ∈ Uᶜ from n)]
  apply buffer_pos
  rw [o.isClosed_compl.closure_eq]
  exact not_not.mpr h

theorem inward_hull (c : Convex ℝ H) (k : (interior H).Nonempty) (m : u ∈ H)
    (t : Graph.Thin T) (o : U ∈ 𝓝 u) :
    ∃ (G : Z ≃ₜ Z) (V : Set Z), PL.Made G ∧ IsOpen V ∧ u ∈ V ∧ closure V ⊆ U ∧
      (∀ x ∈ T, x ∈ closure V → x ∈ V) ∧ (∀ x ∉ V, G x = x) ∧
      ∀ x ∈ V, x ∈ H → G x ∈ interior H := by
  obtain ⟨v,l,i⟩ := direction c k m
  have y : ∀ᶠ x in 𝓝 u, x+v ∈ interior H :=
    (continuous_id.add continuous_const).continuousAt.eventually (isOpen_interior.mem_nhds i)
  obtain ⟨V,w,n,a,b⟩ := safe_region t (inter_mem o y)
  obtain ⟨G,g,r,h⟩ := inward w l
  refine ⟨G,V,g,w,n,fun _ z => (a z).1,b,r,?_⟩
  intro x p q
  obtain ⟨e,j⟩ := h x p
  have u := c.add_smul_sub_mem_interior q (show x+v ∈ interior H from (a (subset_closure p)).2) j
  rwa [add_sub_cancel_left,← e] at u

end
end Tame.Engulf

end
