module

public import Intrexagon.AngularRich

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {p t a b c d i k x y z u v w r s L : ℝ} {F V W : Set ℝ} {A B : Pt}
  {C H U : Set Pt}
open Graph TopologicalSpace

theorem coeff_ne (f : Faithful J) (n : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    a • J.X + b • J.Y - c • J.L ≠ 0 := by
  obtain ⟨e,w⟩ := frame_equiv f
  intro h
  have k (x y z : ℝ) : a*x+b*y-c*z = 0 := by
    obtain ⟨v,u⟩ := e.surjective (-z,x,y)
    rw [w] at u
    simp only [Prod.mk.injEq,neg_inj] at u
    have m : (a • J.X + b • J.Y - c • J.L) v = 0 := by rw [h]; rfl
    simpa [u.1,u.2.1,u.2.2] using m
  rcases n with n|n|n
  · exact n (by simpa using k 1 0 0)
  · exact n (by simpa using k 0 1 0)
  exact n (by simpa using k 0 0 1)

theorem Spans.avoid (s : Spans J H) (f : Faithful J) (n : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    ∃ A ∈ H, a*A.1 + b*A.2 ≠ c := by
  obtain ⟨x,l,m,w⟩ := s _ (coeff_ne (c := c) f (n.imp_right Or.inl))
  refine ⟨_,m,?_⟩
  change a * J.X x + b * J.Y x - c * J.L x ≠ 0 at w
  rwa [l,mul_one,sub_ne_zero] at w

theorem Spans.vary (h : Spans J H) (f : Faithful J) (a b d : ℝ) :
    ∃ B ∈ H, (shear a b B).1 ≠ d := by
  simpa only [shear,one_mul,neg_mul,← sub_eq_add_neg] using
    h.avoid f (b := -(a/b)) (Or.inl one_ne_zero) d

theorem Rich.part (h : Rich J C) {V : Set C} (op : IsOpen V) (v : V.Nonempty) :
    ∃ H ⊆ Subtype.val '' V, IsPreconnected H ∧ Spans J H := by
  obtain ⟨U,o,rfl⟩ := isOpen_induced_iff.mp op
  obtain ⟨x,m⟩ := v
  obtain ⟨H,s,k,g⟩ := h U o ⟨_,m,x.property⟩
  exact ⟨H,fun y my => ⟨⟨y,(s my).2⟩,(s my).1,rfl⟩,k,g⟩

theorem Rich.interior (h : Rich J C) (f : Faithful J) (a b : ℝ)
    {V : Set C} (op : IsOpen V) (v : V.Nonempty) :
    (interior ((fun A : C => (shear a b A).1) '' V)).Nonempty := by
  obtain ⟨H,s,k,g⟩ := h.part op v
  let F (A : Pt) := (shear a b A).1
  have img : F '' H ⊆ (fun A : C => (shear a b A).1) '' V := by
    rintro _ ⟨A,m,rfl⟩
    obtain ⟨x,u,rfl⟩ := s m
    exact ⟨x,u,rfl⟩
  have c := k.image F (continuous_fst.comp (cont_shear a b)).continuousOn
  obtain ⟨A,m,_⟩ := g.vary f a b 0
  obtain ⟨B,n,ne⟩ := g.vary f a b (F A)
  have u := mem_image_of_mem F m
  have w := mem_image_of_mem F n
  rcases ne.lt_or_gt with l|l
  · exact (nonempty_Ioo.mpr l).mono
      (interior_maximal (Ioo_subset_Icc_self.trans ((c.Icc_subset w u).trans img)) isOpen_Ioo)
  exact (nonempty_Ioo.mpr l).mono
    (interior_maximal (Ioo_subset_Icc_self.trans ((c.Icc_subset u w).trans img)) isOpen_Ioo)

theorem generic_width {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    {f : X → ℝ} (c : Continuous f)
    (v : ∀ V, IsOpen V → V.Nonempty → (interior (f '' V)).Nonempty) :
    ∀ᶠ p in residual X, ∀ V ∈ 𝓝 p, f '' V ∈ 𝓝 (f p) := by
  obtain ⟨B,k,_,b⟩ := exists_countable_basis X
  have good : ∀ᶠ p in residual X, ∀ V ∈ B, p ∈ V → f '' V ∈ 𝓝 (f p) := by
    refine (eventually_countable_ball k).mpr fun V vb => ?_
    let W := f ⁻¹' interior (f '' V)
    have o : IsOpen W := isOpen_interior.preimage c
    filter_upwards [Generic.persists o.isClosed_compl] with p h pv
    by_contra a
    have d : p ∈ Wᶜ := fun m => a (mem_interior_iff_mem_nhds.mp m)
    have r := h d
    obtain ⟨U,sub,u,m⟩ := mem_nhds_iff.mp (inter_mem ((b.isOpen vb).mem_nhds pv) r)
    obtain ⟨x,i⟩ := v U u ⟨p,m⟩
    obtain ⟨q,t,rfl⟩ := interior_subset i
    exact (sub t).2 (interior_mono (image_mono (sub.trans inter_subset_left)) i)
  filter_upwards [good] with p g U u
  obtain ⟨V,m,n,s⟩ := b.mem_nhds_iff.mp u
  exact mem_of_superset (g V m n) (image_mono s)

theorem Rich.broad (h : Rich J C) (f : Faithful J) :
    ∀ᶠ A : C in residual C, Broad C A := by
  unfold Broad
  refine eventually_countable_forall.mpr fun a =>
    eventually_countable_forall.mpr fun b => ?_
  let F (A : C) := (shear a b A).1
  have c : Continuous F := (cont_shear a b).fst.comp continuous_subtype_val
  filter_upwards [generic_width c (fun _ o n => h.interior f a b o n)] with A r _ U m
  rw [← map_nhds_subtype_val A] at m
  refine mem_of_superset (r _ (mem_map.mp m)) ?_
  rintro _ ⟨p,w,rfl⟩
  exact ⟨p,w,rfl⟩

theorem Rich.avoid_point (h : Rich J C) (f : Faithful J) (B : Pt) :
    ∀ᶠ A : C in residual C, A.val ≠ B := by
  have c : IsClosed {A : C | A.val = B} := isClosed_eq continuous_subtype_val continuous_const
  filter_upwards [Generic.persists c] with A m e
  obtain ⟨V,s,o,n⟩ := mem_nhds_iff.mp (m e)
  obtain ⟨H,t,_,k⟩ := h.part o ⟨A,n⟩
  obtain ⟨Q,u,v⟩ := k.vary f 0 1 (shear 0 1 B).1
  obtain ⟨x,mx,rfl⟩ := t u
  exact v (congrArg (fun z => (shear 0 1 z).1) (s mx))

end
end Tame.Angle

end
