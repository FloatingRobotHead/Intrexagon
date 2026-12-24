module

public import FlatLimitBracket

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Rear Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P U : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {f : ℝ} {l : LineParam} {D X : Space →ₗ[ℝ] ℝ}

theorem FlatGeometry.bracket (h : FlatGeometry A P U u f l D X)
    (ord : FiveOrder ![u 0,u 1,f,u 4,u 5]) (fixed : K.curve (u 5) = P)
    (ax : X (K.curve (u 1)-P) = 0) (bx : X (K.curve (u 4)-P) = 0)
    (va : 0 < D (K.curve (u 1)-P)) (vb : D (K.curve (u 1)-P) < D (K.curve (u 4)-P)) :
    ∃ w g ep en, FlatBracket A P u w g ep en l D X := by
  let F (s : ℝ × ℝ × (ℝ × ℝ)) : Fin 5 → ℝ := ![s.1,s.2.2.1,s.2.1,s.2.2.2,u 5]
  have cf : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [F] <;> fun_prop
  have near := (cf.tendsto (u 0,f,u 1,u 4)).eventually ord.stable
  rw [nhds_prod_eq,nhds_prod_eq] at near
  obtain ⟨I,hi,Q,hq,sub⟩ := mem_prod_iff.mp near
  obtain ⟨J,hj,V,hv,sub'⟩ := mem_prod_iff.mp hq
  obtain ⟨neg,pos⟩ := FlatLimit.both A.pin.left h.first h.anchor h.ax h.non
  obtain ⟨ep,pe,pi⟩ := (pos.and_eventually (show ∀ᶠ y in 𝓝 (u 0), y ∈ I from hi)).exists
  obtain ⟨en,ne,ni⟩ := (neg.and_eventually (show ∀ᶠ y in 𝓝 (u 0), y ∈ I from hi)).exists
  have behind : ∀ᶠ s in 𝓝 f, D (K.curve s - P) < 0 :=
    ((D.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)).tendsto f
      ).eventually_lt_const h.behind
  obtain ⟨a,b,ab,small⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hj ((A.pin.right.near h.rear h.back.1).and behind))
  obtain ⟨⟨w,hw,_,xw⟩,g,hg,_,xg⟩ := h.back.2 X h.wx h.non (Ioo a b) (Ioo_mem_nhds ab.1 ab.2)
  have all := (ordConnected_Ioo.uIcc_subset hw hg).trans small
  refine ⟨w,g,ep,en,h.good,h.line,fixed,⟨mem_uIoo_of_lt xw xg,fun _ hy _ => (all hy).2.2⟩,
    fun _ hy => (all hy).2.1,pe,ne,ax,bx,va,vb,?_⟩
  filter_upwards [hv] with q hq'
  intro y hy
  have tmp : (y,q) ∈ Q := sub' ⟨(all hy).1,hq'⟩
  exact ⟨sub (show (ep,y,q) ∈ I ×ˢ Q from ⟨pi,tmp⟩),
    sub (show (en,y,q) ∈ I ×ˢ Q from ⟨ni,tmp⟩)⟩

end
end Tame.Ray.Box.Mixed.Sweep

end
