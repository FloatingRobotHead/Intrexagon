module

public import Intrexagon.MatchFinish

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Filter Topology Matching Poly
open scoped OnePoint
attribute [local instance] Double.metric
noncomputable section

theorem chart_criterion : ChartCriterion := by
  intro K no boxes
  obtain ⟨H,B,h⟩ := Matching.shrinking K no boxes
  exact Double.matched_tame h

theorem unknot_of_boxes (K : Knot) (no : ¬ Minor.HasCertificate K) (c : ∀ t, BoxAt K t) :
    IsUnknot (range K.curve) := by
  obtain ⟨H,B,t,S,p,F,m,r,z,f⟩ := shrink_seam K no c
  obtain ⟨M,h,l,_⟩ := t.matching ((Ray.knot_compact K).image OnePoint.continuous_coe).isClosed
    Double.circle_closed
  have pole : M p = firstModel (ax 1) :=
    tendsto_nhds_unique (l.tendsto_at _) (tendsto_const_nhds.congr fun n => (f n).1.symm)
  have edge : MapsTo M (Subdivision.surface S) (firstModel '' Poly.cube) :=
    fun x i => (cube_compact.image
      (unwrap.continuous.comp OnePoint.continuous_coe)).isClosed.mem_of_tendsto
        (l.tendsto_at x) (Eventually.of_forall fun n => (f n).2 i)
  obtain ⟨G,e,q⟩ := Double.affine h
  have u : PreservesRound (F.symm.trans G) := by
    apply PreservesRound.of_plane (z.self_of_nhds.mp m)
    have d := F.symm.continuous.tendsto (F p)
    rw [F.symm_apply_apply] at d
    filter_upwards [d.eventually z,d.eventually (q p pole)] with y i j a
    apply j
    rw [← image_comp]
    exact edge (mem_image_of_mem OnePoint.some (i.mpr (by rwa [F.apply_symm_apply])))
  have k := r.comp u
  change PreservesRound ((F.trans F.symm).trans G) at k
  rw [F.self_trans_symm] at k
  exact (show PreservesRound G from k).pullback (by rw [e]; exact AmbientIsotopic.refl _)

end
end Tame.View

end
