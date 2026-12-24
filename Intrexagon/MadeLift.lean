module

public import Intrexagon.Made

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

def carry (f : U ≃ₜ V) := (Homeomorph.refl ℝ).prodCongr f

theorem Pieces.carry {h : U → V} (a : Pieces h) :
    Pieces (fun x : ℝ × U => (x.1,h x.2)) := by
  intro K k
  obtain ⟨s,fin,g⟩ := a _ (k.image continuous_snd)
  let b (v : U →ᵃ[ℝ] V) := (AffineMap.id ℝ ℝ).prodMap v
  refine ⟨b '' s,fin.image _,?_⟩
  intro x m
  obtain ⟨a,p,e⟩ := g _ ⟨x,m,rfl⟩
  exact ⟨_,⟨a,p,rfl⟩,Prod.ext rfl e⟩

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem Settles.carry (s : Settles F f) : Settles (fun n => PL.carry (F n)) (PL.carry f) := by
  intro D o m
  obtain ⟨E,i,p,⟨y,r⟩,t⟩ := s _ (isOpenMap_snd D o) (m.image _)
  obtain ⟨x,d,e⟩ := i r
  refine ⟨D ∩ Prod.snd ⁻¹' E,inter_subset_left,o.inter (p.preimage continuous_snd),
    ⟨x,d,show x.2 ∈ E by rwa [e]⟩,?_⟩
  exact t.mono fun n h _ b => Prod.ext rfl (h b.2)

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem carry_conv [ProperSpace U] [ProperSpace V]
    (s : Tendsto (fun n => pair (F n)) atTop (𝓝 (pair f))) :
    Tendsto (fun n => pair (carry (F n))) atTop (𝓝 (pair (carry f))) := by
  let addU (a : C(U,V)) : C(ℝ × U,ℝ × V) :=
    ContinuousMap.fst.prodMk (a.comp ContinuousMap.snd)
  let addV (a : C(V,U)) : C(ℝ × V,ℝ × U) :=
    ContinuousMap.fst.prodMk (a.comp ContinuousMap.snd)
  have c : Continuous addU := ContinuousMap.continuous_prodMk.comp
    (continuous_const.prodMk (continuous_id.compCM continuous_const))
  have d : Continuous addV := ContinuousMap.continuous_prodMk.comp
    (continuous_const.prodMk (continuous_id.compCM continuous_const))
  exact ((c.prodMap d).tendsto _).comp s

theorem line_carry [ProperSpace V] {h : (ℝ × V) ≃ₜ (ℝ × V)}
    (p : Rising h) : Made (carry h) := by
  let a : (ℝ × ℝ × V) →ₗ[ℝ] (ℝ × ℝ × V) :=
    ⟨⟨fun x => (x.2.1,x.1,x.2.2),fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have c : Continuous a := (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  let r : (ℝ × ℝ × V) ≃ₜ (ℝ × ℝ × V) := ⟨⟨a,a,fun _ => rfl,fun _ => rfl⟩,c,c⟩
  have g : Both r := ⟨Pieces.single a.toAffineMap,Pieces.single a.toAffineMap⟩
  have b : Rising ((r.trans (carry h)).trans r) := by
    refine ⟨fun x => Prod.ext rfl (p.base (x.1,x.2.2)),?_⟩
    intro x y e l
    exact p.lt (x.1,x.2.2) (y.1,y.2.2) (show x.2.2 = y.2.2 from congrArg (@Prod.snd ℝ V) e) l
  exact g.made.trans (b.made.trans g.made)

theorem Made.carry (h : Made f) : ∀ [ProperSpace U] [ProperSpace V], Made (PL.carry f) := by
  induction h with
  | flat p => intros; exact Made.flat ⟨p.1.carry,p.2.carry⟩
  | line p => intros; exact line_carry p
  | symm _ ih => intros; exact Made.symm ih
  | trans _ _ ih ig => intros; exact Made.trans ih ig
  | limit _ t s ih => intros; exact Made.limit (fun n => ih n) (carry_conv t) s.carry

end
end Tame.PL

end
