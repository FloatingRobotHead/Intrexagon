module

public import Intrexagon.PassArc

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {T D W : Set Space} {a b t : ℝ}

def remap (K : Knot) (M : Space ≃ₜ Space) : Knot where
  curve := M ∘ K.curve
  periodic := fun t => congrArg M (K.periodic t)
  continuous := M.continuous.comp K.continuous
  embedded := fun _ x _ y h => K.embedded x y (M.injective h)

theorem Shell.polish (p : Shell K G a b) (g : PL.Made G) (h : PL.Made H)
    (o : IsOpen W) (m : cube G ⊆ W) (d : IsOpen D) (i : marks K a b ⊆ D) :
    ∃ (J : Space ≃ₜ R3) (P : R3 ≃ₜ R3), PL.Made J ∧ PL.Both P ∧ EqOn J H Dᶜ ∧
      Shell K (J.trans P) a b ∧ cube (J.trans P) ⊆ W := by
  let M := H.trans toR3.symm
  have j := PL.linear toR3L
  have hM := h.trans j.symm.made
  have p' : Shell (remap K M) (M.symm.trans G) a b := by
    refine ⟨p.lt,p.short,?_⟩
    intro t n
    simpa only [remap,comp_apply,Homeomorph.trans_apply,M.symm_apply_apply] using p.sides t n
  have i' : marks (remap K M) a b ⊆ M '' (D ∩ W) := by
    have s {t} (e : K.curve t ∈ marks K a b) : M (K.curve t) ∈ M '' (D ∩ W) :=
      mem_image_of_mem _ ⟨i e,m ((p.rim (mem_range_self _)).mpr e).le⟩
    rintro x (rfl|n)
    · exact s (Or.inl rfl)
    rw [show x = _ from mem_singleton_iff.mp n]
    exact s (Or.inr rfl)
  have m' : cube (M.symm.trans G) ⊆ M '' W := fun x e =>
    ⟨M.symm x,m e,M.apply_symm_apply x⟩
  obtain ⟨P,E,bP,bE,small,fix,box⟩ := p'.adjust
    (PL.Made.trans (PL.Made.symm hM) g) (M.isOpenMap _ (d.inter o)) i'
    (Q := {P | cube P ⊆ M '' W}) (cube_control (M.isOpenMap _ o) m')
  let J := (M.trans E).trans toR3
  let F := toR3.symm.trans P
  have a0 (x : Space) : (J.trans F) x = P (E (M x)) := by
    simp only [J,F,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  have same {x : Space} (n : x ∉ D ∩ W) : E (M x) = M x :=
    fix (mt M.injective.mem_set_image.mp n)
  refine ⟨J,F,(hM.trans bE).trans j.made,j.symm.trans bP,?_,⟨p.lt,p.short,?_⟩,?_⟩
  · intro x n
    change toR3 (E (M x)) = H x
    rw [same (fun k => n k.1)]
    exact toR3.apply_symm_apply _
  · intro t k
    rw [a0]
    exact box.sides t k
  intro x k
  change ‖(J.trans F) x‖ ≤ 1 at k
  rw [a0] at k
  by_contra n
  rw [same (fun h => n h.2)] at k
  exact n (M.injective.mem_set_image.mp (small k))

theorem Shell.add (p : Shell K G a b) (g : PL.Made G) (h : PL.Made H)
    (o : IsOpen W) (m : cube G ⊆ W) (d : IsOpen D) (i : marks K a b ⊆ D) :
    ∃ (J : Space ≃ₜ R3) (T : Set Space), PL.Made J ∧ EqOn J H Dᶜ ∧
      T ⊆ W ∧ Links K J T a b := by
  obtain ⟨J,P,hj,hp,fix,q,sub⟩ := p.polish g h o m d i
  have eq : J '' skin (J.trans P) = P.symm '' Poly.cube := by
    rw [P.image_symm]
    exact image_preimage_eq (P ⁻¹' Poly.cube) J.surjective
  exact ⟨J,_,hj,fix,fun _ e => sub (Poly.cube_iff.mp e).le,
    Links.rechart q.links (by rw [eq]; exact Poly.cube_round.image hp.symm)⟩

end
end Tame.View

end
