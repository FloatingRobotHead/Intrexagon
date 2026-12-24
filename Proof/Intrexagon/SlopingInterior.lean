module

public import Intrexagon.LineSupport
public import Intrexagon.SegmentAxis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Support Chord Level
noncomputable section

variable {a b d i j k t l r p m x M : ℝ} {J : Camera} {K : Knot} {S T : Set ℝ}

theorem vertical_test (_hi : front J K p i) (same : proj J K p i = proj J K p j)
    (mj : j ∈ Ioo l r) (live : ∀ y ∈ Icc l r, front J K p y)
    (inj : InjOn (proj J K p) (Icc l r))
    (test : ∀ y ∈ Icc l r, ConeBound J K p M i y) :
    ∃ k ∈ Ioo l r, (proj J K p k).1 ≠ (proj J K p j).1 := by
  by_contra! bad
  obtain ⟨u,v,_,mem,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (Ioo_mem_nhds mj.1 mj.2)
  have t := sub.trans Ioo_subset_Icc_self
  have ff : ContinuousOn (proj J K p) (Icc u v) :=
    fun _ a => (view_ct (live _ (t a))).continuousWithinAt
  have f : InjOn (fun x => (proj J K p x).2) (Icc u v) := fun _ x _ y e =>
    inj (t x) (t y) (Prod.ext ((bad _ (sub x)).trans (bad _ (sub y)).symm) e)
  have hv := interval_cover ff.snd f (Icc_mem_nhds_iff.mp mem)
  obtain ⟨_,w,y,e,rfl⟩ := (straddle_of_nhds hv).1
  have q := test _ (t e)
  simp only [ConeBound,same,bad _ (sub e),sub_self,abs_zero,mul_zero,sub_nonpos] at q
  exact (not_lt_of_ge q) w

theorem listed_of_straight (a : Faithful J)
    (hi : front J K p i) (same : proj J K p i = proj J K p j)
    (ht : alt J K p i ≠ alt J K p j)
    (mj : j ∈ Ioo l r) (live : ∀ y ∈ Icc l r, front J K p y)
    (inj : InjOn (proj J K p) (Icc l r))
    (test : ∀ᶠ x in 𝓝 i, ∀ y ∈ Icc l r, ConeBound J K p M x y)
    (flat : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r,
      det (proj J K p x - proj J K p j) (proj J K p y - proj J K p j) = 0) :
    ∃ m d, {x | normal J m d x = normal J m d (K.curve p)} ∈ planes K ∧
      normal J m d (K.curve i) = normal J m d (K.curve p) := by
  obtain ⟨k,mk,diff⟩ := vertical_test hi same mj live inj test.self_of_nhds
  obtain ⟨m,d,line⟩ := on_line (X := proj J K p) diff (flat k (Ioo_subset_Icc_self mk))
  have cf : ContinuousOn (proj J K p) (Icc l r) :=
    fun _ e => (view_ct (live _ e)).continuousWithinAt
  have f : InjOn (fun x => (proj J K p x).1) (Icc l r) := by
    intro u x v y e
    change (proj J K p u).1 = (proj J K p v).1 at e
    exact inj x y (Prod.ext e (by rw [line _ x,line _ y,e]))
  have cover : ∀ᶠ x in 𝓝 (proj J K p i).1, ∃ u ∈ Icc l r, proj J K p u = (x,m*x+d) := by
    rw [same]
    filter_upwards [interval_cover (g := fun x => (proj J K p x).1) cf.fst f mj] with x hx
    obtain ⟨t,mt,rfl⟩ := hx
    exact ⟨t,mt,Prod.ext rfl (line t mt)⟩
  have high (z) (v : z ∈ Ioo l r) :
      ∀ᶠ u in 𝓝 z, (proj J K p u).2 = m*(proj J K p u).1+d :=
    (eventually_mem_set.mpr (Icc_mem_nhds v.1 v.2)).mono line
  exact ⟨m,d,three_listed a hi (live _ (Ioo_subset_Icc_self mj))
    (live _ (Ioo_subset_Icc_self mk)) ht same diff (high j mj).self_of_nhds
    (high k mk).self_of_nhds (low_support hi cover test)
    ((high j mj).mono fun _ e => e.ge) ((high k mk).mono fun _ e => e.le)⟩

theorem reframe (f : Faithful J) (g : Bond J K p i j) (e : b ≠ 0)
    (mj : j ∈ Ioo l r) (live : ∀ u ∈ Icc l r, front J K p u)
    (inj : InjOn (proj J K p) (Icc l r))
    (flat : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, det (proj J K p x - proj J K p j)
      (proj J K p y - proj J K p j) = 0)
    (test : ∀ᶠ m in 𝓝 i, ∀ n ∈ Icc l r, ConeBound (look J a b) K p M m n) :
    ∃ m d, {x | normal (look J a b) m d x = normal (look J a b) m d (K.curve p)} ∈ planes K ∧
      normal (look J a b) m d (K.curve i) = normal (look J a b) m d (K.curve p) := by
  have eq : proj (look J a b) K p i = proj (look J a b) K p j := by
    rw [proj_look,proj_look,g.same]
  have h' : InjOn (proj (look J a b) K p) (Icc l r) := by
    intro m hm n hn y
    rw [proj_look,proj_look] at y
    exact inj hm hn ((undo a e).injective y)
  have line (m) (hm : m ∈ Icc l r) (n) (hn : n ∈ Icc l r) :
      det (proj (look J a b) K p m - proj (look J a b) K p j)
        (proj (look J a b) K p n - proj (look J a b) K p j) = 0 := by
    simp only [proj_look]
    exact shear_collinear (flat _ hm _ hn) _ _
  have fi : front (look J a b) K p i := g.low
  have ht : alt (look J a b) K p i ≠ alt (look J a b) K p j := g.lt.ne
  exact listed_of_straight (faithful_look f a e) fi eq ht mj live h' test line

theorem product_inner {P : ℝ → ℝ → Prop} (mj : j ∈ Ioo l r)
    (h : ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), P w.1 w.2) :
    ∃ x z : ℝ, j ∈ Ioo x z ∧ Icc x z ⊆ Icc l r ∧
      ∀ᶠ m in 𝓝 i, ∀ n ∈ Icc x z, P m n := by
  rw [nhds_prod_eq] at h
  obtain ⟨S,s,T,u,y⟩ := mem_prod_iff.mp h
  obtain ⟨x,z,_,mem,box⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem u (Icc_mem_nhds mj.1 mj.2))
  exact ⟨x,z,Icc_mem_nhds_iff.mp mem,box.trans inter_subset_right,
    (eventually_mem_set.mpr s).mono fun m b n d =>
      y (show (m,n) ∈ S ×ˢ T from ⟨b,(box d).1⟩)⟩

theorem CleanPlane.reject (c : CleanPlane J K p) (f : Faithful J)
    (g : Bond J K p i j) (nz : ordinate J K p j ≠ 0) (weak : ¬ OrdinaryFull J K p i j)
    (mj : j ∈ Ioo l r) (live : ∀ u ∈ Icc l r, front J K p u)
    (inj : InjOn (proj J K p) (Icc l r))
    (flat : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, det (proj J K p x - proj J K p j)
      (proj J K p y - proj J K p j) = 0) : False := by
  obtain ⟨a,b,N,e,h⟩ := rational_test g.low g.high g.same weak
  obtain ⟨x,z,jm,sub,test⟩ := product_inner (P := ConeBound (look J a b) K p N) mj h
  obtain ⟨m,d,r,y⟩ := reframe (a := a) (b := b) (M := N) f g e jm
    (fun _ m => live _ (sub m)) (inj.mono sub) (fun _ h _ k => flat _ (sub h) _ (sub k)) test
  have oi : i ∈ ordinary J K p := g.on.trans_ne nz
  exact c.avoid a b e m d r i oi y

theorem CleanPlane.thick (c : CleanPlane J K p)
    (w : LineLaw J K p .plane)
    (g : Bond J K p i j) (nz : ordinate J K p j ≠ 0) (weak : ¬ OrdinaryFull J K p i j)
    (mj : j ∈ Ioo l r) (rl : r < l+1) (live : ∀ u ∈ Icc l r, front J K p u) :
    (interior (body J K p l r)).Nonempty := by
  by_contra bad
  have q := Ioo_subset_Icc_self mj
  have flat (x) (a : x ∈ Icc l r) (y) (b : y ∈ Icc l r) :
      det (proj J K p x - proj J K p j) (proj J K p y - proj J K p j) = 0 :=
    Section.collinear (convex_convexHull ℝ _) bad (in_body _ _ _ q)
      (in_body _ _ _ a) (in_body _ _ _ b)
  obtain ⟨k,n,km⟩ := ((Split.other w.split g.high (proj J K p j)).and_eventually
    (eventually_mem_set.mpr (Icc_mem_nhds mj.1 mj.2))).exists
  have ord : ¬ Distinguished J K p .plane (proj J K p j).2 := by
    rintro ⟨z,_⟩
    exact nz (z.resolve_right (by intro e; cases e))
  have inj := line_inj w (sub_ne_zero.mpr n) (fun _ => ord)
    (mj.1.trans mj.2) rl live (flat _ km)
  exact c.reject w.faithful g nz weak mj live inj flat

end
end Tame.Graph

end
