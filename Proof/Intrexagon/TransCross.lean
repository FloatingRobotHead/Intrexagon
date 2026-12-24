module

public import Intrexagon.TransAlign

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

variable {x y v : R3} {S T : Set R3} {k l : Code} {E F G : R3 ≃ₜ R3}

theorem Axial.cut (p : Axial S x v G) {L : R3 →ₗ[ℝ] ℝ} (h : L v = 1) :
    ∃ H : R3 ≃ₜ R3, PL.Both H ∧ H 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, (z+x ∈ S ↔ (H z).1 = 0) ∧ (H z).2.1 = L z := by
  obtain ⟨a,b,t,U,q,w⟩ := p
  have c : Continuous (L ∘ G.symm) := L.continuous_of_finiteDimensional.comp G.symm.continuous
  have r : PL.Pieces (L ∘ G.symm) :=
    (PL.Pieces.single L.toAffineMap).comp a.2 G.symm.continuous
  obtain ⟨A,d,e⟩ := shear_map c r
  have j : G.symm 0 = 0 := G.symm_apply_eq.mpr b.symm
  let u (z : R3) := z - (G z).2.1 • v
  have n : Tendsto u (𝓝 0) (𝓝 0) := by
    have i : Continuous u := continuous_id.sub (G.continuous.snd.fst.smul continuous_const)
    simpa [u,b] using i.tendsto 0
  refine ⟨G.trans A,a.trans d,by rw [Homeomorph.trans_apply,b,e]; simp [shear,show G.symm (0,0,0) = 0 from j],?_⟩
  filter_upwards [q,n q,t] with z m l k
  have g := w _ m _ l (G z).2.1 (sub_sub_cancel z _)
  have f : G (z-(G z).2.1 • v) = ((G z).1,0,(G z).2.2) := by
    have eq : G (u z) = G z - (G z).2.1 • second := by rw [← g,sub_sub_cancel]
    refine eq.trans ?_
    ext <;> simp [second]
  rw [Homeomorph.trans_apply,e,shear]
  refine ⟨k,?_⟩
  change (G z).2.1 + L (G.symm ((G z).1,0,(G z).2.2)) = L z
  rw [← f,G.symm_apply_apply,map_sub,map_smul,h,smul_eq_mul,mul_one,add_sub_cancel]

def At (S T : Set R3) (x y : R3) : Prop :=
  ∃ H : R3 ≃ₜ R3, PL.Both H ∧ H 0 = 0 ∧ ∀ᶠ z in 𝓝 (0:R3),
    (z+x ∈ S ↔ (H z).1 = 0) ∧ (z+y ∈ T ↔ (H z).2.1 = 0)

def swap : R3 ≃ₜ R3 :=
  { toFun := fun x => (x.2.1,x.1,x.2.2)
    invFun := fun x => (x.2.1,x.1,x.2.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem swap_pl : PL.Both swap := by
  have t : PL.Pieces swap := by
    intro D _
    have h := Writes.ident D id
    exact h.snd.fst.prod (h.fst.prod h.snd.snd)
  exact ⟨t,t⟩

theorem At.symm (p : At S T x y) : At T S y x := by
  obtain ⟨E,h,e,q⟩ := p
  exact ⟨E.trans swap,h.trans swap_pl,by rw [Homeomorph.trans_apply,e]; rfl,
    q.mono fun _ a => ⟨a.2,a.1⟩⟩

theorem transverse_plane (p : Fits S x k E) (q : Fits T y l F) (b : x ∈ S)
    (t : tangent k ⊔ tangent l = ⊤) (d : 2 ≤ Module.finrank ℝ (tangent l)) : At S T x y := by
  obtain ⟨L,m,n⟩ := q.planar d
  obtain ⟨v,h,r⟩ := unit_along m ((sup_comm _ _).trans t) q.base (q.nice _ q.base)
  have u : v ≠ 0 := fun e => by simp [e] at r
  obtain ⟨G,g⟩ := p.axis b h u
  obtain ⟨H,a,e,w⟩ := g.cut r
  have j : Tendsto (fun z => z+y) (𝓝 0) (𝓝 y) := by
    have c : Continuous (fun z => z+y) := continuous_id.add continuous_const
    simpa only [zero_add] using c.tendsto 0
  refine ⟨H,a,e,?_⟩
  filter_upwards [w,j.eventually n] with z c f
  exact ⟨c.1,by rw [c.2,f,add_sub_cancel_right]⟩

theorem generic_at (p : Round S) (q : Round T) :
    Dense {v | ∀ x ∈ S, ∀ y ∈ T, x-y = v → At S T x y} := by
  refine (generic_fit p q).mono ?_
  intro v h x a y b e
  obtain ⟨k,l,E,F,u,w,r⟩ := h _ a _ b e
  rcases one_planar r with d|d
  · exact (transverse_plane w u b ((sup_comm _ _).trans r) d).symm
  exact transverse_plane u w a r d

end
end Tame.Transverse

end
