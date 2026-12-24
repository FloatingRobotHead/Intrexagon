module

public import ArmEndDef

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {K : Knot} {P J : Set Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}

namespace SectionInterval

theorem lift_between (sj : SectionInterval K P J) (hp : IsClosed P) {z y : ℝ}
    (hz : K.curve z ∈ J) (hy : K.curve y ∈ J) :
    ∃ s, K.curve s = K.curve y ∧ ∀ u ∈ uIcc z s, K.curve u ∈ J := by
  rw [sj.join hz] at hy
  obtain ⟨s,eq,on⟩ := K.section_interval hp (sj.on_plane hz) hy
  exact ⟨s,eq,sj.inside hz on⟩

end SectionInterval

def Incoming (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d a : ℝ) (rev : Bool) : Prop :=
  ∃ᶠ s in 𝓝 a, (if rev then a < s else s < a) ∧ d < H (K.curve s)

namespace Incoming
variable {a s y : ℝ} {rev : Bool}

theorem shift (h : Incoming K H d a rev) (eq : K.curve s = K.curve y) :
    Incoming K H d (a + (y-s)) rev ∧ ∀ u : ℝ, K.curve (u + (y-s)) = K.curve u := by
  have period := period_of_curve_eq eq
  refine ⟨?_,period⟩
  have cv : Tendsto (fun t => t + (y-s)) (𝓝 a) (𝓝 (a+(y-s))) :=
    (continuous_id.add continuous_const).tendsto a
  intro bad
  obtain ⟨u,⟨left,pos⟩,no⟩ := (h.and_eventually (cv.eventually bad)).exists
  exact no ⟨by simpa using left,by rwa [period]⟩

theorem final_arc (h : Incoming K H d a rev) (sj : SectionInterval K P J)
    (hp : IsClosed P) (eq : P = {x | H x = d})
    (ha : K.curve a ∈ J) (hy : K.curve y ∈ J) :
    ∃ b, Incoming K H d b rev ∧ (if rev then y ≤ b else b ≤ y) ∧
      ∀ u ∈ uIcc b y, K.curve u ∈ J := by
  obtain ⟨s,es,arc⟩ := sj.lift_between hp ha hy
  have ord : if rev then s ≤ a else a ≤ s := by
    cases rev
    · simp only [Bool.false_eq_true,↓reduceIte]
      by_contra! bad
      obtain ⟨u,⟨left,pos⟩,right⟩ := (h.and_eventually (lt_mem_nhds bad)).exists
      have ht := sj.on_plane (arc u (by rw [uIcc_of_ge bad.le]; exact ⟨right.le,le_of_lt left⟩))
      rw [eq] at ht
      exact pos.ne' ht
    · simp only [↓reduceIte]
      by_contra! bad
      obtain ⟨u,⟨left,pos⟩,right⟩ := (h.and_eventually (gt_mem_nhds bad)).exists
      have ht := sj.on_plane (arc u (by rw [uIcc_of_le bad.le]; exact ⟨le_of_lt left,right.le⟩))
      rw [eq] at ht
      exact pos.ne' ht
  obtain ⟨hb,period⟩ := h.shift es
  refine ⟨_,hb,?_,?_⟩
  · cases rev <;> simp only [Bool.false_eq_true,↓reduceIte] at ord ⊢ <;> linarith
  intro u hu
  rw [← show u-(y-s)+(y-s) = u from sub_add_cancel _ _,period]
  apply arc
  rw [mem_uIcc] at hu ⊢
  rcases hu with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨by linarith,by linarith⟩
  exact Or.inr ⟨by linarith,by linarith⟩

end Incoming
end
end Tame.Ray.Box

end
