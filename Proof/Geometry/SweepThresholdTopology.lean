module

public import SweepThresholdLift
public import SweepTripleExtract

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {rev : Bool} {m : ℕ} {P : Space} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}
    {μ : ℕ → ℝ} {z : ℕ → Triple} {p : ℝ}

theorem axis_inside {B U : Space} {a b : ℝ} (ha : 1 < a) (hb : a ≤ b) :
    B + a • U ∈ segment ℝ (B + U) (B + b • U) := by
  let f : ℝ →ᵃ[ℝ] Space := AffineMap.lineMap B (B+U)
  have e (t) : f t = B + t • U := by
    rw [show f t = _ from AffineMap.lineMap_apply_module' _ _ _,add_sub_cancel_left,add_comm]
  have m : a ∈ segment ℝ (1:ℝ) b := by
    rw [segment_eq_Icc (ha.le.trans hb)]
    exact ⟨ha.le,hb⟩
  have h := mem_image_of_mem f m
  rwa [image_segment,e,e,e,one_smul] at h

structure RearLimit (K : Knot) (J : Set Space) (u : Fin 6 → ℝ) (W Z P : Space) : Prop where
  inside : K.curve '' uIcc (u 2) (u 3) ⊆ J
  left : u 1 ≠ u 2
  right : u 3 ≠ u 4
  rear : W ∈ K.curve '' uIcc (u 2) (u 3)
  tip : Z ∈ K.curve '' uIcc (u 2) (u 3)
  clear : ∀ Y ∈ segment ℝ W Z, ∀ F ∈ K.curve '' uIcc (u 2) (u 3), P ∉ segment ℝ Y F

theorem rear_of_lifts (s : Limit p rev μ z) (hp : 0 < p) (hs : p < 1)
    (fixed : ∀ i, (z i).P = P)
    (cv : Tendsto v atTop (𝓝 u)) (lifts : ∀ i, Lifted A m rev P (v i))
    (rear : (K.curve (u 2) = s.W ∧ K.curve (u 3) = s.Z) ∨
      (K.curve (u 2) = s.Z ∧ K.curve (u 3) = s.W))
    (eq₁ : K.curve (u 1) = s.A + s.v • longitudinal s.A s.W s.Z p)
    (eq₄ : K.curve (u 4) = s.A + s.g • longitudinal s.A s.W s.Z p)
    (clear : ∀ Y ∈ segment ℝ (K.curve (u 2)) (K.curve (u 3)),
      ∀ F ∈ K.curve '' uIcc (u 2) (u 3), P ∉ segment ℝ Y F) :
    RearLimit K A.J u s.W s.Z P := by
  let U := longitudinal s.A s.W s.Z p
  let C := K.curve '' uIcc (u 2) (u 3)
  have fst : K.curve (u 2) ∈ C := mem_image_of_mem _ left_mem_uIcc
  have snd : K.curve (u 3) ∈ C := mem_image_of_mem _ right_mem_uIcc
  have hy : s.W ∈ C ∧ s.Z ∈ C ∧ segment ℝ s.W s.Z = segment ℝ (K.curve (u 2)) (K.curve (u 3)) := by
    rcases rear with ⟨hw,hz⟩|⟨hz,hw⟩
    · exact ⟨hw ▸ fst,hz ▸ snd,by rw [hw,hz]⟩
    exact ⟨hw ▸ snd,hz ▸ fst,by rw [hw,hz,segment_symm]⟩
  have out : ∀ Y ∈ segment ℝ s.W s.Z, ∀ F ∈ C, P ∉ segment ℝ Y F := by
    rw [hy.2.2]
    exact clear
  have blend : s.A + U ∈ segment ℝ s.W s.Z := by
    unfold U longitudinal
    rw [add_sub_cancel]
    exact ⟨1-p,p,(sub_pos.mpr hs).le,hp.le,sub_add_cancel _ _,rfl⟩
  have pre : P = s.A + s.a • U := tendsto_nhds_unique tendsto_const_nhds
    (s.tracks.first_hit.congr fun i => fixed _)
  refine ⟨?_,?_,?_,hy.1,hy.2.1,out⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact rear_limit cv A.right_closed (fun i => (lifts i).arc) _ hf
  · intro e
    apply out _ blend _ fst
    rw [pre,← e,eq₁]
    exact axis_inside s.order.1 s.order.2.1.le
  intro e
  apply out _ blend _ snd
  rw [pre,e,eq₄]
  exact axis_inside s.order.1 (s.order.2.1.trans s.order.2.2).le

end
end Tame.Ray.Box.Mixed.Sweep

end
