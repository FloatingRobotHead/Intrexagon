module

public import Intrexagon.AngularOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {p t a b c d j k x y z u v w r s L : ℝ} {I V : Set ℝ} {A B : Pt}
  {C H U : Set Pt}
open Graph
variable {g : ℝ → ℝ} {σ m : ℝ}

def Nonlinear (g : ℝ → ℝ) (I : Set ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, x < y → ∀ m c : ℝ, ∃ z ∈ Ioo x y, g z ≠ m*z+c

theorem Spans.off_line (s : Spans J H) (f : Faithful J) (a : ℝ)
    (nb : b ≠ 0) (m c : ℝ) :
    ∃ B ∈ H, (shear a b B).2 ≠ m*(shear a b B).1+c := by
  have o : -m ≠ 0 ∨ b⁻¹+m*(a/b) ≠ 0 := by
    by_cases k : m = 0
    · exact Or.inr (by simpa [k] using inv_ne_zero nb)
    exact Or.inl (neg_ne_zero.mpr k)
  obtain ⟨B,h,u⟩ := s.avoid f o c
  refine ⟨B,h,fun z => u ?_⟩
  simp only [shear] at z
  linear_combination z

theorem GraphAt.patch (h : GraphAt C A a b g) (u : A ∈ C)
    (r : Rich J C) (f : Faithful J) :
    ∃ I ∈ 𝓝 (shear a b A).1, Nonlinear g I ∧
      ∀ x ∈ I, (x,g x) ∈ shear a b '' C := by
  obtain ⟨V,o,m,s⟩ := mem_nhdsWithin.mp h.graph
  obtain ⟨l,u',w,q⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.interval _ (inter_mem_nhdsWithin C (o.mem_nhds m)))
  let I := Ioo l u'
  have t : I ∈ 𝓝 (shear a b A).1 := isOpen_Ioo.mem_nhds w
  refine ⟨I,t,?_,fun x b => image_mono inter_subset_left (q b)⟩
  intro x e y d xy M c
  let U := V ∩ (fun B => (shear a b B).1) ⁻¹' Ioo x y
  have ou : IsOpen U := o.inter (isOpen_Ioo.preimage (continuous_fst.comp (cont_shear a b)))
  have eu : (U ∩ C).Nonempty := by
    obtain ⟨z,hz,h⟩ := exists_between xy
    have inz : z ∈ I := by
      exact ⟨e.1.trans hz,h.trans d.2⟩
    obtain ⟨B,⟨k,l⟩,q⟩ := q inz
    exact ⟨B,⟨l,by change (shear a b B).1 ∈ Ioo x y; rw [q]; exact ⟨hz,h⟩⟩,k⟩
  obtain ⟨H,j,_,p⟩ := r U ou eu
  obtain ⟨B,l,k⟩ := p.off_line f a h.nz M c
  obtain ⟨⟨v,n⟩,q⟩ := j l
  exact ⟨_,n,by rw [show g (shear a b B).1 = (shear a b B).2 from s ⟨v,q⟩]; exact k⟩

theorem Nonlinear.smul (h : Nonlinear g I) (n : σ ≠ 0) :
    Nonlinear (fun x => σ*g x) I := by
  intro x e y d a m c
  obtain ⟨z,u,s⟩ := h x e y d a (m/σ) (c/σ)
  refine ⟨z,u,fun k => s ?_⟩
  field_simp
  linarith only [k]

theorem Nonlinear.strict (h : Nonlinear g I) (v : ConvexOn ℝ I g) :
    StrictConvexOn ℝ I g := by
  apply strictConvexOn_of_slope_strict_mono_adjacent v.1
  intro x y z u w xy yz
  have r := v.slope_mono_adjacent u w xy yz
  apply r.lt_of_ne
  intro e
  have p := v.1.ordConnected.out u w (show y ∈ Icc x z from ⟨xy.le,yz.le⟩)
  let m := (g y - g x)/(y-x)
  obtain ⟨a,⟨l,k⟩,off⟩ := h x u y p xy m (g y-m*y)
  have b := v.1.ordConnected.out u p (show a ∈ Icc x y from ⟨l.le,k.le⟩)
  have d := v.secant_mono p u b xy.ne k.ne l.le
  rw [← neg_div_neg_eq (g x-g y),neg_sub,neg_sub] at d
  have d' := v.slope_mono_adjacent b w k yz
  rw [← e,← neg_div_neg_eq (g y-g a),neg_sub,neg_sub] at d'
  have eq := le_antisymm d' d
  have f := (div_eq_iff (sub_ne_zero.mpr k.ne)).mp eq
  exact off (by unfold m; linarith only [f])

end
end Tame.Angle

end
