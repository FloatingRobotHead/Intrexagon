module

public import ArcLate
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Arc
open Set Filter Topology

private theorem accessible_zero {r s : ℝ} {x : ℝ → ℝ} (cx : Continuous x)
    (pr : 0 < x r) (ns : x s < 0) :
    ∃ z ∈ uIoo r s, x z = 0 ∧ z ∈ closure {t | t ∈ uIoo r s ∧ 0 < x t} := by
  obtain ⟨z,hz,u,v⟩ := isPreconnected_closed_iff.mp isPreconnected_uIcc
    (closure {t | 0 < x t}) {t | x t ≤ 0} isClosed_closure (isClosed_le cx continuous_const)
    (fun t _ => (lt_or_ge 0 (x t)).imp (fun p => subset_closure p) id)
    ⟨r,left_mem_uIcc,subset_closure pr⟩ ⟨s,right_mem_uIcc,ns.le⟩
  have e : x z = 0 := le_antisymm v (closure_minimal
    (preimage_mono (f := x) Ioi_subset_Ici_self) (isClosed_Ici.preimage cx) u)
  have a : r ≠ z := fun eq => pr.ne' (eq.symm ▸ e)
  have b : s ≠ z := fun eq => ns.ne (eq.symm ▸ e)
  have i : z ∈ uIoo r s := by
    rcases mem_uIcc.mp hz with h|h
    · exact mem_uIoo_of_lt (h.1.lt_of_ne a) (h.2.lt_of_ne b.symm)
    exact mem_uIoo_of_gt (h.1.lt_of_ne b) (h.2.lt_of_ne a.symm)
  exact ⟨z,i,e,(show IsOpen (uIoo r s) from isOpen_Ioo).inter_closure ⟨i,u⟩⟩

theorem contacts_unordered {r s m : ℝ} (x f : ℝ → ℝ) (cx : Continuous x) (cf : Continuous f)
    (pr : 0 < x r) (ns : x s < 0)
    (ends : ∀ z ∈ uIcc r s, x z = 0 →
      0 < f z ∧ f z < m)
    (w g : ℝ) :
    ∃ z ∈ uIoo r s, ∃ β : ℝ, 0 < β ∧ β < 1 ∧ (1-β)*x z + β*g = 0 ∧
      0 < (1-β)*f z + β*w ∧ (1-β)*f z + β*w < m ∧ f z < m ∧
      (g = 0 → z ∈ closure {z' | z' ∈ uIoo r s ∧ 0 < x z'}) := by
  let X (b t : ℝ) := (1-b)*x t + b*g
  let F (b t : ℝ) := (1-b)*f t + b*w
  have a : Continuous (fun p : ℝ × ℝ => X p.1 p.2) := by unfold X; fun_prop
  have b : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by unfold F; fun_prop
  have good : ∀ᶠ β in 𝓝 (0:ℝ), ∀ z ∈ uIcc r s, X β z = 0 →
      0 < F β z ∧ F β z < m ∧ f z < m := by
    apply eventually_on_uIcc tendsto_const_nhds tendsto_const_nhds
    intro z hz
    rw [← nhds_prod_eq]
    by_cases e : x z = 0
    · obtain ⟨l,h⟩ := ends z hz e
      have d := (cf.comp continuous_snd).tendsto ((0:ℝ),z)
      have k := b.tendsto ((0:ℝ),z)
      filter_upwards [k.eventually_const_lt (show 0 < F 0 z by simpa [F] using l),
        k.eventually_lt_const (show F 0 z < m by simpa [F] using h),
        d.eventually_lt_const h] with p u v y _
      exact ⟨u,v,y⟩
    filter_upwards [(a.tendsto ((0:ℝ),z)).eventually_ne (by simpa [X] using e)] with p u v
    exact (u v).elim
  have t (z) : Tendsto (fun β => X β z) (𝓝[>] 0) (𝓝 (x z)) := by
    have ct : Continuous (fun β => X β z) := by unfold X; fun_prop
    simpa [X] using (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have signs := ((t r).eventually_const_lt pr).and ((t s).eventually_lt_const ns)
  have small : ∀ᶠ β : ℝ in 𝓝[>] 0, β ∈ Ioo 0 1 :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  obtain ⟨β,⟨p,k⟩,⟨q,l⟩,hβ⟩ := (small.and (signs.and (good.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨z,i,h,j⟩ := accessible_zero (x := X β) (by unfold X; fun_prop) q l
  obtain ⟨l₁,l₂,l₃⟩ := hβ z (uIoo_subset_uIcc_self i) h
  refine ⟨z,i,β,p,k,h,l₁,l₂,l₃,fun e => closure_mono ?_ j⟩
  rintro y ⟨hy,v⟩
  refine ⟨hy,pos_of_mul_pos_right ?_ (sub_pos.mpr k).le⟩
  simpa [X,e] using v

end Tame.Arc

end
