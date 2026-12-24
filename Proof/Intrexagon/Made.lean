module

public import Intrexagon.FiberApprox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
def Settles (F : ℕ → U ≃ₜ V) (f : U ≃ₜ V) : Prop :=
  ∀ D : Set U, IsOpen D → D.Nonempty → ∃ E ⊆ D, IsOpen E ∧ E.Nonempty ∧
    ∀ᶠ n in atTop, EqOn (F n) f E

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem Settles.symm (s : Settles F f) : Settles (fun n => (F n).symm) f.symm := by
  intro D o m
  obtain ⟨E,h,p,b,t⟩ := s _ (o.preimage f.continuous) (m.preimage f.surjective)
  refine ⟨f '' E,image_subset_iff.mpr h,f.isOpenMap _ p,b.image _,?_⟩
  filter_upwards [t] with n a
  rintro _ ⟨y,r,rfl⟩
  rw [Homeomorph.symm_apply_apply]
  exact (F n).symm_apply_eq.mpr (a r).symm

inductive Made : {X Y : Type u} → [NormedAddCommGroup X] → [NormedSpace ℝ X] →
    [NormedAddCommGroup Y] → [NormedSpace ℝ Y] → (X ≃ₜ Y) → Prop where
  | flat {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : X ≃ₜ Y} (p : Both h) : Made h
  | line {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
      {h : (ℝ × X) ≃ₜ (ℝ × X)} (p : Rising h) : Made h
  | symm {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : X ≃ₜ Y} (p : Made h) : Made h.symm
  | trans {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [ProperSpace Y] {h : X ≃ₜ Y} {k : Y ≃ₜ Z}
      (p : Made h) (q : Made k) : Made (h.trans k)
  | limit {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : X ≃ₜ Y} {H : ℕ → X ≃ₜ Y}
      (p : ∀ n, Made (H n)) (t : Tendsto (fun n => pair (H n)) atTop (𝓝 (pair h)))
      (s : Settles H h) : Made h

theorem Both.made (p : Both f) : Made f := Made.flat p

theorem Rising.made [ProperSpace V] {H : (ℝ × V) ≃ₜ (ℝ × V)} (h : Rising H) :
    Made H := Made.line h

theorem made_refl (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] :
    Made (Homeomorph.refl U) := (linear (ContinuousLinearEquiv.refl ℝ U)).made

theorem Made.uniform (h : ∀ n, Made (F n)) (s : Settles F f)
    (a : TendstoUniformly (fun n => F n) f atTop)
    (b : TendstoUniformly (fun n => (F n).symm) f.symm atTop) : Made f := by
  have t : Tendsto (fun n => (pair (F n)).1) atTop (𝓝 (pair f).1) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      fun _ _ => a.tendstoUniformlyOn
  have u : Tendsto (fun n => (pair (F n)).2) atTop (𝓝 (pair f).2) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      fun _ _ => b.tendstoUniformlyOn
  exact Made.limit h (t.prodMk_nhds u) s

end
end Tame.PL

end
