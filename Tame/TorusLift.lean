module

public import Tame.TorusBase
public import Mathlib.Topology.TietzeExtension

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram
open Set Topology

variable {X V : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace V] [T2Space V] [NormalSpace V]

theorem extend_fiber {Y : Type} [TopologicalSpace Y] [TietzeExtension.{0,0} Y]
    {p : X → V} (cp : Continuous p) (f : C(X,Y)) (same : Function.FactorsThrough f p) :
    ∃ B : C(V,Y), ∀ x, B (p x) = f x := by
  let P : C(X,range p) := ⟨rangeFactorization p,cp.rangeFactorization⟩
  have q : IsQuotientMap P :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective P.continuous
  have fac : Function.FactorsThrough f P := fun {_ _} e => same (congrArg Subtype.val e)
  obtain ⟨B,hB⟩ := (q.lift f fac).exists_restrict_eq (isCompact_range cp).isClosed
  exact ⟨B,fun x => (DFunLike.congr_fun hB (P x)).trans (DFunLike.congr_fun (q.lift_comp f fac) x)⟩

theorem translate_height {u : X → ℝ × V} (cu : Continuous u) (h : C(X,ℝ))
    (same : ∀ x y, (u x).2 = (u y).2 → h x - (u x).1 = h y - (u y).1) :
    ∃ H : Time → (ℝ × V) ≃ₜ (ℝ × V),
      Continuous (fun z : Time × ℝ × V => H z.1 z.2) ∧
      Continuous (fun z : Time × ℝ × V => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧ ∀ x, H 1 (u x) = (h x,(u x).2) := by
  obtain ⟨B,eq⟩ := extend_fiber cu.snd ⟨fun x => h x - (u x).1,h.continuous.sub cu.fst⟩
    (fun {x y} => same x y)
  let H (t : Time) : (ℝ × V) ≃ₜ (ℝ × V) :=
    { toFun x := (x.1 + t.val * B x.2,x.2)
      invFun x := (x.1 - t.val * B x.2,x.2)
      left_inv x := by simp
      right_inv x := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have c : Continuous fun z : Time × ℝ × V => z.1.val * B z.2.2 := by fun_prop
  refine ⟨H,(continuous_snd.fst.add c).prodMk continuous_snd.snd,
    (continuous_snd.fst.sub c).prodMk continuous_snd.snd,fun x => ?_,fun x => ?_⟩
  · simp [H]
  · simp [H,eq x]

open OneHole Real in
theorem isotopic_of_torus_height (h : ℝ → ℝ) (ch : Continuous h)
    (same : ∀ s t, torusScreen s = torusScreen t →
      h s - -torusHeight s = h t - -torusHeight t) :
    AmbientIsotopic (range (fun x : Icc 0 (2*π) => liftPoint (torusScreen x) (h x)))
      (torusTrefoil true) := by
  let v (x : Icc 0 (2*π)) := refPoint true x
  have hv : range v = torusTrefoil true := by
    rw [show range v = refPoint true '' Icc 0 (2*π) from range_domRestrict (refPoint true) (Icc 0 (2*π))]
    simpa only [zero_add] using! (ref_period true).image_Icc (by positivity) 0
  have cv : Continuous v := (continuous_refPoint true).comp continuous_subtype_val
  obtain ⟨H,c,d,start,eq⟩ := translate_height (heightChart.continuous.comp cv)
    ⟨_,ch.comp continuous_subtype_val⟩ (fun s t => same s t)
  apply AmbientIsotopic.symm
  convert diagram_motion H c d start (torusTrefoil true) using 1
  rw [← hv,← range_comp]
  exact congrArg range (funext fun x => congrArg heightChart.symm (eq x).symm)

end Tame.Diagram

end
