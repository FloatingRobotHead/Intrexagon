module

public import Intrexagon.AngularOnlyHigher

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r s : ℝ} {D : Set ℝ} {A B : Pt}
  {C H : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip} {S : Set ℝ}

theorem angle_lower (f : Faithful J) (n : depth J K t p < 0)
    (l : Bond J K p i t) : SameAngle J K t p i := by
  apply Central.angle ⟨l.low,l.same⟩ f n
  intro h
  exact l.lt.ne (by simp only [alt,ray,h])

theorem factor_positive (n : depth J K t p < 0) (fi : front J K p i)
    (h : alt J K p i < alt J K p t) : 0 < factor J K t p i := by
  have l := factor_lt n fi (faces.mpr n) h
  simpa only [factor,depth_self,zero_mul] using l

theorem Scene.two_sides (s : Scene J K t D C p) (a : Bond J K p i t)
    (b : Bond J K p t j) (h : Convex ℝ H)
    (hi : ∀ᶠ x in 𝓝 i, proj J K p x ∈ H)
    (hj : ∀ᶠ x in 𝓝 j, proj J K p x ∈ H) :
    proj J K p t ∈ interior H := by
  have ai := angle_lower s.world.faithful s.neg a
  have aj := angle_higher s.world.faithful s.neg b
  have k := s.thick ai a.low h hi
  have y : proj J K t p ∈ H := (a.same.trans (center s.neg)) ▸ hi.self_of_nhds
  rw [center s.neg]
  by_contra m
  obtain ⟨φ,v⟩ := supports_at h k m
  let A := proj J K t p
  let S := H ∩ {X | φ X = φ A}
  have cs : Convex ℝ S := h.inter (convex_hyperplane φ.isLinear (φ A))
  have hit : ∀ᶠ B in 𝓝[C] A, ∃ a : ℝ, a ≠ 0 ∧ A + a • (B-A) ∈ S := by
    have fi := (a.low.near tendsto_const_nhds tendsto_id).1
    have fj := (b.high.near tendsto_const_nhds tendsto_id).1
    have pi := (factor_cont tendsto_const_nhds tendsto_id a.low t).eventually
      (lt_mem_nhds (factor_positive s.neg a.low a.lt))
    have pj := (factor_cont tendsto_const_nhds tendsto_id b.high t).eventually
      (gt_mem_nhds (factor_negative s.neg b.high b.lt))
    filter_upwards [s.sel.cover.others ai (inter_mem hi (inter_mem fi pi)),
      s.sel.cover.others aj (inter_mem hj (inter_mem fj pj))] with B ⟨x,⟨hx,fx,px⟩,dx,ex⟩ ⟨z,⟨hz,fz,pz⟩,dz,ez⟩
    have ax : A + factor J K t p x • (B-A) ∈ H := by
      rw [← ex]; exact read s.neg.ne dx fx ▸ hx
    have az : A + factor J K t p z • (B-A) ∈ H := by
      rw [← ez]; exact read s.neg.ne dz fz ▸ hz
    refine ⟨_,px.ne',ax,?_⟩
    have g : φ (B-A) = 0 := by
      have u : φ _ ≤ φ A := v.le _ ax
      have w : φ _ ≤ φ A := v.le _ az
      rw [map_add,map_smul,smul_eq_mul,add_le_iff_nonpos_right] at u w
      exact le_antisymm (nonpos_of_mul_nonpos_right u px) (nonneg_of_mul_nonpos_right w pz)
    change φ _ = φ A
    rw [map_add,map_smul,g,smul_zero,add_zero]
  obtain ⟨x,xs⟩ := s.spanning cs ⟨y,rfl⟩ hit
  exact (v.lt _ (interior_mono inter_subset_left xs)).ne (interior_subset xs).2

end
end Tame.Angle

end
