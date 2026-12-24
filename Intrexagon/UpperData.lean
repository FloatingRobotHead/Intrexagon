module

public import Intrexagon.UpperGap
public import Intrexagon.MixedWeak

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l : ℝ} {f g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
open Engulf

structure Pending (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (L b t : ℝ) : Prop
    extends Ascent f L b t where
  off : ordinate J K p b ≠ 0
  apart : (f t).2 ≠ (f b).2
  traces : Traced J K p f (Icc L t) (Ioo b t) (Ico L b)
  fiber : CutFiber J K p f (Icc L t) (Ioc b t) (Ico L b) b

structure LocalStep (f : ℝ → Strip) (L b t : ℝ) (M : Strip ≃ₜ Strip) : Prop where
  height : ∀ x, (M x).1 = x.1
  thin : ∀ v, Thin (M ∘ f) (Icc L t) v
  center : M (f t) = f t
  cut : ∀ᶠ v in 𝓝 (f b).2, ∀ x : Strip, x.2 = v → M x = x
  kept : ∀ i ∈ Icc L t, ∀ j ∈ Icc L t, adverse f (Ioo b t) (Ico L b) i j →
    (M (f i)).2 = (M (f j)).2 → Still f (Icc L t) M i ∧ Still f (Icc L t) M j

theorem Ascent.open_pieces (h : Ascent f L b t) :
    Pieces f (Icc L t) (Ioo b t) (Ico L b) :=
  ⟨isCompact_Icc,h.cont,h.inj,h.inner,Ico_subset_Icc_self.trans h.exterior⟩

theorem Pending.errors (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p) :
    WeakErrors f (Icc L t) (Ioo b t) (Ico L b) :=
  h.traces.errors h.open_pieces dust.sparse

theorem LocalStep.at_cut (u : LocalStep f L b t M) : M (f b) = f b :=
  u.cut.self_of_nhds _ rfl

theorem LocalStep.survive (u : LocalStep f L b t M) (c : ContinuousOn f (Icc L t))
    (m : i ∈ Icc L t) (e : ((M ∘ f) i).2 = ((M ∘ f) b).2) :
    (f i).2 = (f b).2 ∧ Still f (Icc L t) M i := by
  simp only [Function.comp_apply,u.at_cut] at e
  have d := M.injective (u.cut.self_of_nhds _ e)
  have x : (f i).2 = (f b).2 := (congrArg Prod.snd d).symm.trans e
  refine ⟨x,?_⟩
  have k : Tendsto (fun j => (f j).2) (𝓝[Icc L t] i) (𝓝 (f b).2) := x ▸ c.snd i m
  exact (k.eventually u.cut).mono fun _ y => y _ rfl

theorem Pending.next (h : Pending J K p f L b t) (u : LocalStep f L b t M)
    (dust : Graph.CleanPlane J K p) : Pending J K p (M ∘ f) L b t := by
  have k := h.open_pieces
  have d := k.mapped M
  have tr : Traced J K p (M ∘ f) (Icc L t) (Ioo b t) (Ico L b) := by
    intro i mi j mj l e
    simp only [Function.comp_apply,u.height] at l
    obtain ⟨y,x⟩ := u.kept _ (k.last mj) _ (k.first mi) ⟨mj,mi,l⟩ e.symm
    simp only [Function.comp_apply,y.at_point (k.last mj),x.at_point (k.first mi)] at e
    have s := h.traces _ mi _ mj l e
    exact ⟨s.aligned,s.off,s.weak,s.high.still x,s.low.still y⟩
  have small := (tr.errors d dust.sparse).small
  rw [← adverse_bad d] at small
  refine ⟨⟨h.cut,d.cont,d.inj,u.thin,small,(u.height _).trans h.zero,
    fun _ m => (u.height _).trans_lt (h.negative _ m)⟩,h.off,?_,tr,fun e => (h.off e).elim,?_⟩
  · simpa only [Function.comp_apply,u.center,u.at_cut] using h.apart
  intro _ i mi e
  obtain ⟨v,w⟩ := u.survive h.cont mi e
  obtain ⟨a,g⟩ := h.fiber.2 h.off i mi v
  refine ⟨a.still w,?_⟩
  intro j mj y l
  simp only [Function.comp_apply,u.height] at l
  exact g j mj (u.survive h.cont mj y).1 l

theorem LocalStep.near_cut (h : EqOn M id (wall (f t).2 δ))
    (z : δ < dist (f b).2 (f t).2) :
    ∀ᶠ v in 𝓝 (f b).2, ∀ x : Strip, x.2 = v → M x = x := by
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds z)] with v w x e
  exact h (show x.2 ∉ ball (f t).2 δ from fun m => w.not_gt (e ▸ m))

end
end Tame.Level

end
