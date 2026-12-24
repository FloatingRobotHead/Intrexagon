module

public import Intrexagon.DoubleMetric
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma WeakSakuma.Puncture

def Heights (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → T, Continuous f → ∃ a : X → ℝ, Continuous a ∧ ∀ x, modOne (a x) = f x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem affine_heights (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Heights V := by
  exact real_lift

theorem mod_sub {s t : ℝ} (e : modOne s = modOne t) : modOne (s-t) = 0 := by
  unfold modOne at *
  rw [AddCircle.coe_sub,e,sub_self]

theorem mod_sub_zero {s t : ℝ} (e : modOne t = 0) : modOne (s-t) = modOne s := by
  unfold modOne at *
  rw [AddCircle.coe_sub,e,sub_zero]

theorem double_heights [FiniteDimensional ℝ V] (dim : 1 < Module.finrank ℝ V) :
    Heights (OnePoint V) := by
  intro f c
  let J := involution (0:V) ∘ (OnePoint.some : V → OnePoint V)
  have op : IsOpenEmbedding J := (involution 0).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  obtain ⟨a,ca,la⟩ := affine_heights V _ (c.comp OnePoint.continuous_coe)
  obtain ⟨b,cb,lb⟩ := affine_heights V _ (c.comp op.continuous)
  have rank : 1 < Module.rank ℝ V := by rw [← Module.finrank_eq_rank]; exact_mod_cast dim
  have conn := isConnected_compl_singleton_of_one_lt_rank rank (0:V)
  let A := ({(0:V)} : Set V)ᶜ
  have ci : ContinuousOn (invAt (0:V)) A := by
    unfold invAt
    have di := (continuous_id.dist (continuous_const (y := (0:V)))).continuousOn (s := A)
    exact ((((di.inv₀ fun x h => dist_ne_zero.mpr h).pow 2).smul
      (continuous_id.sub continuous_const).continuousOn).add continuousOn_const)
  let d (x : V) := b x - a (invAt 0 x)
  have cd : ContinuousOn d A := cb.continuousOn.sub (ca.comp_continuousOn ci)
  have m (x : V) (u : x ∈ A) : modOne (d x) = 0 := by
    apply mod_sub
    rw [lb,la]
    exact congrArg f (swap_of_ne (show x ≠ 0 from u))
  obtain ⟨p,hp⟩ := conn.nonempty
  have same : EqOn d (fun _ => d p) A :=
    (AddCircle.isCoveringMap_coe (1:ℝ)).eqOn_of_comp_eqOn conn.isPreconnected cd
      continuousOn_const (fun x u => (m x u).trans (m p hp).symm) hp rfl
  let g : OnePoint V → ℝ := fun z => z.elim (b 0 - d p) a
  have k (x : V) : g (J x) = b x - d p := by
    rcases eq_or_ne x 0 with e|n
    · rw [e,show J 0 = ∞ from swap_self _]
      rfl
    rw [show J x = ↑(invAt 0 x) from swap_of_ne n]
    change a (invAt 0 x) = _
    have l : b x - a (invAt 0 x) = d p := same n
    linarith
  have ct : Continuous (g ∘ J) := (cb.sub continuous_const).congr fun x => (k x).symm
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro z
    induction z using OnePoint.rec with
    | coe z => exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.mp (ca.continuousAt (x := z))
    | infty =>
      rw [← show J 0 = ∞ from swap_self _]
      exact op.continuousAt_iff.mp ct.continuousAt
  intro z
  induction z using OnePoint.rec with
  | coe z => exact la z
  | infty =>
    rw [← show J 0 = ∞ from swap_self _,k,mod_sub_zero (m p hp)]
    exact lb _

end
end Tame.Brown

end
