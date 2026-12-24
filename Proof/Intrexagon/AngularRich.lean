module

public import Intrexagon.AngularGraph
public import Intrexagon.AngularCover

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {t a d i j k x y z u v w r s L : ℝ} {I D F V : Set ℝ}
  {C H U : Set Pt}

def Spans (J : Camera) (H : Set Pt) :=
  ∀ F : View.Form, F ≠ 0 → ∃ v : Space, J.L v = 1 ∧ (J.X v,J.Y v) ∈ H ∧ F v ≠ 0

def Rich (J : Camera) (C : Set Pt) :=
  ∀ U : Set Pt, IsOpen U → (U ∩ C).Nonempty →
    ∃ H ⊆ U ∩ C, IsPreconnected H ∧ Spans J H

def Bent (K : Knot) (t : ℝ) (I : Set ℝ) :=
  ∀ V ⊆ I, View.Window K t V → ¬ View.Planar K t V

theorem choose_at (w : View.Window K t I) (m : x ∈ I) :
    ∃ J : Camera, Faithful J ∧ depth J K t x < 0 := by
  obtain ⟨y,my,off⟩ := w.turn (ray K x t)
  have nz := View.ray_ne (w.sub m) K
  have nn := View.ray_ne (w.sub my) K
  have no : ray K x t ∉ Submodule.span ℝ {ray K t y} := by
    intro h
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp h
    have n : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at e
      exact nz (by unfold View.ray; rw [← neg_sub (K.curve t)]; exact neg_eq_zero.mpr e.symm)
    exact off (Submodule.mem_span_singleton.mpr ⟨a⁻¹,by rw [← e,inv_smul_smul₀ n]; rfl⟩)
  obtain ⟨Y,u,v,z⟩ := Level.normal_two (ray K x t) (ray K t y)
  obtain ⟨J,_,one,_,_,f⟩ := Level.choose_camera nn no u v z
  exact ⟨J,f,faces.mp (by rw [front,one]; exact one_pos)⟩

theorem shared_ray (n : depth J K t y ≠ 0) (e : y ∈ View.onRay K t (ray K t x)) :
    proj J K t y = proj J K t x := by
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp
    (show ray K t y ∈ Submodule.span ℝ {ray K t x} from e)
  have m : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e
    exact n (by rw [depth,← e,map_zero])
  simp only [proj,alt,← e,map_smul,smul_eq_mul,mul_inv_rev,mul_assoc,
    inv_mul_cancel_left₀ m]

theorem span_of_bent (_w : View.Window K t I) (h : ¬ View.Planar K t I)
    (n : ∀ i ∈ I, depth J K t i ≠ 0) :
    Spans J (proj J K t '' I) := by
  intro F nf
  obtain ⟨i,m,s⟩ : ∃ i ∈ I, F (ray K t i) ≠ 0 :=
    by_contra fun k => h ⟨F,nf,fun i mi => by_contra fun z => k ⟨i,mi,z⟩⟩
  refine ⟨alt J K t i • ray K t i,?_,⟨i,m,?_⟩,?_⟩
  · rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ (n _ m)
  · simp only [proj,map_smul,smul_eq_mul]
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (n _ m)) s

theorem rich_closure (w : View.Window K t I) (h : Bent K t I)
    (n : ∀ i ∈ I, depth J K t i ≠ 0) :
    Rich J (closure (proj J K t '' I)) := by
  intro U op hit
  obtain ⟨z,u,m⟩ := hit
  obtain ⟨_,v,x,mx,rfl⟩ := mem_closure_iff.mp m U op u
  obtain ⟨y,⟨my,cy⟩,e⟩ := w.capture mx
  have vy : proj J K t y ∈ U := (shared_ray (n _ my) e).symm ▸ v
  obtain ⟨l,r,⟨ly,yr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (w.opened.mem_nhds my) ((angle_ct (n _ my)) (op.mem_nhds vy)))
  have s : Ioo l r ⊆ I := sub.trans inter_subset_left
  have j : View.Window K t (Ioo l r) := ⟨isOpen_Ioo,isPreconnected_Ioo,s.trans w.sub,
    cy _ (Ioo_mem_nhds ly yr)⟩
  refine ⟨_,?_,isPreconnected_Ioo.image _ (show ContinuousOn (proj J K t) (Ioo l r)
    from fun i mi => (angle_ct (n _ (s mi))).continuousWithinAt),
    span_of_bent j (h _ s j) (fun i mi => n _ (s mi))⟩
  rintro _ ⟨i,mi,rfl⟩
  exact ⟨(sub mi).2,subset_closure (mem_image_of_mem _ (s mi))⟩

theorem rich_angles (w : View.Window K t I) (h : Bent K t I) :
    ∃ (J : Camera) (C : Set Pt) (D : Set ℝ), Faithful J ∧ C.Nonempty ∧ IsCompact C ∧
      Rich J C ∧ D ⊆ I ∧ (∀ i ∈ D, depth J K t i < 0) ∧ MinimalCover (proj J K t) D C := by
  obtain ⟨x,m,z⟩ := w.changing_point
  obtain ⟨J,f,n⟩ := choose_at w m
  obtain ⟨l,r,_,mem,sub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (w.opened.mem_nhds m) ((depth_ct J K t).continuousAt (gt_mem_nhds n)))
  have small : Ioo l r ⊆ Icc l r := Ioo_subset_Icc_self
  have lx := mem_interior_iff_mem_nhds.mpr mem
  rw [interior_Icc] at lx
  have s : Icc l r ⊆ I := sub.trans inter_subset_left
  have neg (i) (mi : i ∈ Icc l r) : depth J K t i < 0 := (sub mi).2
  have nj := fun i mi => (neg i (small mi)).ne
  have w' : View.Window K t (Ioo l r) :=
    ⟨isOpen_Ioo,isPreconnected_Ioo,small.trans (s.trans w.sub),z _ (isOpen_Ioo.mem_nhds lx)⟩
  have k := rich_closure w' (fun V e => h _ (e.trans (small.trans s))) nj
  have a : ContinuousOn (proj J K t) (Icc l r) :=
    fun i mi => (angle_ct (neg i mi).ne).continuousWithinAt
  have co := isCompact_Icc.image_of_continuousOn a
  have cp := co.closure_of_subset (image_mono small)
  obtain ⟨D,v,d⟩ := minimal_cover isCompact_Icc a cp
    (closure_minimal (image_mono small) co.isClosed)
  exact ⟨J,_,D,f,⟨_,subset_closure (mem_image_of_mem _ lx)⟩,cp,k,v.trans s,
    fun i mi => neg _ (v mi),d⟩

end
end Tame.Angle

end
