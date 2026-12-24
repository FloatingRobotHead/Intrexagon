module

public import Intrexagon.BandAssembly

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j r z : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}

theorem localize {α : Type*} [MetricSpace α] {v : α} {g : ℝ → α} {p : ℝ → Prop}
    (k : IsCompact D) (c : ContinuousOn g D)
    (h : ∀ i ∈ D, g i = v → ∀ᶠ j in 𝓝[D] i, p j) :
    ∃ ρ > 0, ∀ i ∈ D, dist (g i) v < ρ → p i := by
  let U := interior {i | i ∈ D → p i}
  have ck := (k.diff isOpen_interior).image_of_continuousOn
    (c.mono (sdiff_subset : D \ U ⊆ D))
  have out : v ∉ g '' (D \ U) := by
    rintro ⟨i,⟨mi,n⟩,e⟩
    exact n (mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp (h i mi e)))
  obtain ⟨ρ,pos,m⟩ := Metric.mem_nhds_iff.mp (ck.isClosed.isOpen_compl.mem_nhds out)
  refine ⟨ρ,pos,fun i mi d => ?_⟩
  have a : i ∈ U := by
    by_contra n
    exact m (show g i ∈ ball v ρ from d) ⟨i,⟨mi,n⟩,rfl⟩
  exact interior_subset a mi

theorem window {a c : ℝ} (ac : a < c) (mi : i ∈ Icc a c) {p : ℝ → Prop}
    (h : ∀ᶠ j in 𝓝[Icc a c] i, p j) :
    ∃ s t, s < t ∧ Icc s t ⊆ Icc a c ∧ Icc s t ∈ 𝓝[Icc a c] i ∧ ∀ j ∈ Icc s t, p j := by
  obtain ⟨d,pos,m⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let r := d/2
  have hr := half_pos pos
  have dr := half_lt_self pos
  let s := max a (i-r)
  let t := min c (i+r)
  have w : Icc s t ⊆ Icc a c := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  refine ⟨s,t,max_lt (lt_min ac (mi.1.trans_lt (lt_add_of_pos_right _ hr)))
    (lt_min ((sub_lt_self _ hr).trans_le mi.2)
      ((sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr))),w,?_,?_⟩
  · have a := Icc_mem_nhds (sub_lt_self i hr) (lt_add_of_pos_right i hr)
    filter_upwards [mem_nhdsWithin_of_mem_nhds a,self_mem_nhdsWithin] with x m n
    exact ⟨max_le n.1 m.1,le_min n.2 m.2⟩
  intro j mj
  have h1 := (max_le_iff.mp mj.1).2
  have h2 := (le_min_iff.mp mj.2).2
  have e : j ∈ ball i d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    unfold r at h1 h2
    constructor <;> linarith
  exact m e (w mj)

theorem separates {s t : ℝ} (h : Thin f D u) (w : s < t) (sub : Icc s t ⊆ D) :
    ∃ i ∈ Icc s t, (f i).2 ≠ u := by
  by_contra! all
  have a := left_mem_Icc.mpr w.le
  have b := right_mem_Icc.mpr w.le
  obtain ⟨k,m,z⟩ := h s (sub a) t (sub b) w (all s a) (all t b)
  exact z (all k (Ioo_subset_Icc_self m))

theorem intervals (h : HalfFrame f A b C e P Q F) :
    (∃ a c, a < c ∧ insert b P = Icc a c ∧ (a = b ∨ c = b)) ∧
    (∃ a c, a < c ∧ insert b Q = Icc a c ∧ (a = b ∨ c = b)) := by
  rcases sides h.div h.cut with ⟨a,c⟩|⟨a,c⟩
  · exact ⟨⟨A,b,h.cut.1,a,Or.inr rfl⟩,⟨b,C,h.cut.2,c,Or.inl rfl⟩⟩
  exact ⟨⟨b,C,h.cut.2,a,Or.inl rfl⟩,⟨A,b,h.cut.1,c,Or.inr rfl⟩⟩

end
end Tame.Tip

end
