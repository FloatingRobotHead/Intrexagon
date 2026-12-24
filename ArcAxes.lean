module

public import Tame.Statement
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Arc

open Set in
theorem plane_through_pair (u v : Space) :
    ∃ G : Space →ₗ[ℝ] ℝ, G ≠ 0 ∧ G u = 0 ∧ G v = 0 := by
  let w : Bool → Space := fun i => if i then u else v
  let M := Submodule.span ℝ (range w)
  have proper : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have dim := finrank_le_of_span_eq_top (v := w) eq
    norm_num [Space, finrank_euclideanSpace] at dim
  obtain ⟨G, gn, sub⟩ := M.exists_le_ker_of_lt_top proper
  exact ⟨G, gn, sub (Submodule.subset_span ⟨true,rfl⟩),
    sub (Submodule.subset_span ⟨false,rfl⟩)⟩

theorem plane_rank {H : Space →ₗ[ℝ] ℝ} (nh : H ≠ 0) : Module.finrank ℝ H.ker = 2 := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero nh
  rw [finrank_euclideanSpace_fin] at h
  exact Nat.add_right_cancel (show Module.finrank ℝ H.ker + 1 = 2 + 1 from h)

theorem plane_basis {H : Space →ₗ[ℝ] ℝ} {u v : Space}
    (nh : H ≠ 0) (hu : H u = 0) (hv : H v = 0) (nz : u ≠ 0)
    (off : v ∉ Submodule.span ℝ {u}) : Submodule.span ℝ {u,v} = H.ker := by
  have sub : Submodule.span ℝ {u,v} ≤ H.ker :=
    Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hu,Set.singleton_subset_iff.mpr hv⟩)
  apply Submodule.eq_of_le_of_finrank_le sub
  rw [plane_rank nh]
  have lt : Submodule.span ℝ {u} < Submodule.span ℝ {u,v} :=
    lt_of_le_not_ge (Submodule.span_mono (by simp))
      fun h => off (h (Submodule.subset_span (by simp)))
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  rwa [finrank_span_singleton nz] at dim

theorem off_span {u v : Space} (F : Space →ₗ[ℝ] ℝ) (fu : F u = 0) (fv : F v ≠ 0) :
    v ∉ Submodule.span ℝ {u} := by
  intro mem
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp mem
  simp [fu] at fv

theorem span_with_normal {W : Submodule ℝ Space} {H : Space →ₗ[ℝ] ℝ} {n u v : Space}
    (hn : H n ≠ 0) (hu : H u = 0) (hv : H v = 0) (nz : u ≠ 0)
    (off : v ∉ Submodule.span ℝ {u}) (nW : n ∈ W) (uW : u ∈ W) (vW : v ∈ W) : W = ⊤ := by
  have nh : H ≠ 0 := fun e => hn (by rw [e]; rfl)
  apply top_unique
  rw [← H.span_singleton_sup_ker_eq_top hn,← plane_basis nh hu hv nz off]
  exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr nW))
    (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨uW,Set.singleton_subset_iff.mpr vW⟩))

theorem span_triangle {E F G M : Space} {H : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (he : H E = d) (hf : H F = d) (hg : H G = d) (off : H M ≠ d)
    (ne : G ≠ F) (non : E-F ∉ Submodule.span ℝ {G-F}) :
    Submodule.span ℝ {M-E,F-E,G-E} = ⊤ := by
  let W := Submodule.span ℝ {M-E,F-E,G-E}
  have f : F-E ∈ W := Submodule.subset_span (by simp)
  have g : G-E ∈ W := Submodule.subset_span (by simp)
  refine span_with_normal (H := H) (n := M-E) (by simpa [he] using sub_ne_zero.mpr off)
    (by simp [hf,hg]) (by simp [he,hf]) (sub_ne_zero.mpr ne) non
    (Submodule.subset_span (by simp)) ?_ ?_
  · simpa using W.sub_mem g f
  simpa using W.neg_mem f

theorem lateral_zero {H X : Space →ₗ[ℝ] ℝ} {v t y : Space}
    (nh : H ≠ 0) (hv : H v = 0) (nv : v ≠ 0) (xv : X v = 0)
    (ht : H t = 0) (xt : X t ≠ 0) (hy : H y = 0) (xy : X y = 0) :
    y ∈ Submodule.span ℝ {v} := by
  have sub : Submodule.span ℝ {v} ≤ H.ker ⊓ X.ker :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hv,xv⟩)
  have strict : H.ker ⊓ X.ker < H.ker :=
    lt_of_le_not_ge inf_le_left fun h => xt (h (show t ∈ H.ker from ht)).2
  have dim := Submodule.finrank_lt_finrank_of_lt strict
  rw [plane_rank nh] at dim
  rw [Submodule.eq_of_le_of_finrank_le sub (by rw [finrank_span_singleton nv]; exact Nat.le_of_lt_succ dim)]
  exact ⟨hy,xy⟩

theorem normal_axes {H : Space →ₗ[ℝ] ℝ} {D : Space} (hn : H ≠ 0) (hd : D ≠ 0)
    (hz : H D = 0) :
    ∃ F X : Space →L[ℝ] ℝ, F D = 1 ∧ X D = 0 ∧
      ∃ Y : Space, H Y = 0 ∧ F Y = 0 ∧ X Y = 1 := by
  have plane := plane_rank hn
  have lt : Submodule.span ℝ {D} < H.ker := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)) ?_
    intro e
    rw [← e,finrank_span_singleton hd] at plane
    contradiction
  obtain ⟨Y,hy,off⟩ := Set.not_subset.mp (show ¬ (H.ker : Set Space) ⊆
    (Submodule.span ℝ {D} : Set Space) from lt.not_ge)
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one ℝ hd
  obtain ⟨b,hb,eq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem off inferInstance
  have zero : b D = 0 := by
    have h : b D ∈ Submodule.map b (Submodule.span ℝ {D}) :=
      ⟨D,Submodule.subset_span (Set.mem_singleton _),rfl⟩
    rw [eq] at h
    exact h
  let x := (b Y)⁻¹ • b
  have xu : x D = 0 := by simp [x,zero]
  have xt : x Y = 1 := by simp [x,hb]
  let l := a - a Y • x
  have lu : l D = 1 := by simp [l,xu,ha]
  have lt : l Y = 0 := by simp [l,xt]
  exact ⟨⟨l,l.continuous_of_finiteDimensional⟩,⟨x,x.continuous_of_finiteDimensional⟩,
    lu,xu,Y,hy,lt,xt⟩

theorem separate_axes {H X F : Space →ₗ[ℝ] ℝ} {v t : Space}
    (nh : H ≠ 0) (hv : H v = 0) (ht : H t = 0) (xv : X v = 0)
    (xt : X t ≠ 0) (fv : F v ≠ 0) :
    ∀ x y : Space, F x = F y → X x = X y → H x = H y → x = y := by
  intro x y f a h
  have nv : v ≠ 0 := fun e => fv (by rw [e,map_zero])
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
    (lateral_zero (X := X) (y := x-y) nh hv nv xv ht xt
      (by rw [map_sub,h,sub_self]) (by rw [map_sub,a,sub_self]))
  have eq := congrArg F hr
  rw [map_smul,smul_eq_mul,map_sub,f,sub_self] at eq
  exact sub_eq_zero.mp (by rw [← hr,(mul_eq_zero.mp eq).resolve_right fv,zero_smul])

theorem axes {H X F : Space →ₗ[ℝ] ℝ} {v t : Space}
    (nh : H ≠ 0) (hv : H v = 0) (ht : H t = 0)
    (xv : X v = 0) (xt : 0 < X t) (fv : F v = 1) :
    ∃ n : Space, H n = 1 ∧ X n = 0 ∧ F n = 0 ∧
      (∀ x y : Space, F x = F y → X x = X y → H x = H y → x = y) := by
  obtain ⟨p, hp⟩ : ∃ p : Space, H p ≠ 0 := by
    by_contra! h
    exact nh (by ext p; exact h p)
  let z := (H p)⁻¹ • p
  have hz : H z = 1 := by simp only [z,map_smul,smul_eq_mul,inv_mul_cancel₀ hp]
  let w := z - (X z / X t) • t
  have hw : H w = 1 := by simp [w,hz,ht]
  have xw : X w = 0 := by
    simp only [w,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ xt.ne',sub_self]
  let n := w - F w • v
  have hn : H n = 1 := by simp [n,hw,hv]
  have xn : X n = 0 := by simp [n,xw,xv]
  have fn : F n = 0 := by simp [n,fv]
  exact ⟨n,hn,xn,fn,separate_axes nh hv ht xv xt.ne' (fv ▸ one_ne_zero)⟩

end Tame.Arc

end
