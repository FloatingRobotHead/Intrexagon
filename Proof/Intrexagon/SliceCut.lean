module

public import Intrexagon.SliceMarks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {A B : Set Pt} {q d w u v : Pt} {m x y r : ℝ}

variable {a b : ℚ} {J : Camera} {K : Knot} {p i j L c R M : ℝ} {T : Set Pt}

theorem interior_axes (n : (b:ℝ) ≠ 0) (L R : ℝ) :
    axes a b n u '' interior (body J K p L R) =
      interior (convexHull ℝ ((axes a b n u ∘ proj J K p) '' Icc L R)) := by
  rw [body,axes_interior,image_image]
  rfl

theorem blocks_half (n : (b:ℝ) ≠ 0)
    (out : proj J K p j ∉ interior (body J K p L R))
    (v : ∀ k ∈ Icc L R, ConeBound (look J a b) K p M j k ∧ proj J K p j ≠ proj J K p k) :
    Blocks ((axes a b n u ∘ proj J K p) '' Icc L R) (axes a b n u (proj J K p j)) := by
  constructor
  · rw [← interior_axes]
    exact fun m => out (((axes _ _ _ _).injective.mem_set_image).mp m)
  rintro _ ⟨k,m,rfl⟩ e
  refine (vertical n (v _ m).1 e.symm).lt_of_ne ?_
  exact fun y => (v _ m).2 ((axes _ _ _ _).injective (Prod.ext e.symm y))

theorem cut_aux (sp : Split J K p) (d : Thin T) (n : (b:ℝ) ≠ 0)
    (h : Bond J K p i c) (ni : ¬ Corner J K p i) (nc : ¬ Corner J K p c)
    (mc : c ∈ Ioo L R) (cv : ContinuousOn (proj J K p) (Icc L R))
    (test : ∀ᶠ j in 𝓝 i, ∀ k ∈ Icc L R, ConeBound (look J a b) K p M j k ∧
        (proj J K p j = proj J K p k → proj J K p j ∈ T))
    (avoid : ∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p L c) ∧
      proj J K p j ∉ interior (body J K p c R))
    (sep : Disjoint (interior (body J K p L c)) (interior (body J K p c R))) :
    ∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p L R) := by
  let u := proj J K p c
  let G := axes a b n u
  let F := G ∘ proj J K p
  let A := F '' Icc L c
  let B := F '' Icc c R
  have sl : Icc L c ⊆ Icc L R := Icc_subset_Icc le_rfl mc.2.le
  have sr : Icc c R ⊆ Icc L R := Icc_subset_Icc mc.1.le le_rfl
  have eq : A ∪ B = F '' Icc L R := by
    unfold A B
    rw [← image_union,Icc_union_Icc_eq_Icc mc.1.le mc.2.le]
  have dc : Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B)) := by
    unfold A B F G
    rw [← interior_axes,← interior_axes]
    exact disjoint_image_of_injective G.injective sep
  have ok : ∀ᶠ j in 𝓝 i, proj J K p j ∉ T → Blocks A (F j) ∧ Blocks B (F j) := by
    filter_upwards [test,avoid] with j k e v
    have l (w) (m : w ∈ Icc L R) := And.intro (k w m).1 (mt (k w m).2 v)
    exact ⟨blocks_half n e.1 (fun _ t => l _ (sl t)),blocks_half n e.2 (fun _ t => l _ (sr t))⟩
  have x := upper_data n (a := a) (u := u) rfl (Icc_mem_nhds mc.1 mc.2) nc eq
  have data : Visits A B := by
    refine ⟨branch_data n rfl (cv.mono sl) (right_mem_Icc.mpr mc.1.le),
      branch_data n rfl (cv.mono sr) (left_mem_Icc.mpr mc.2.le),?_,x.1,x.2.1,x.2.2,
      under_data sp d n h.low h.same ni ok⟩
    rw [eq]
    rintro _ ⟨k,m,rfl⟩ e
    have zi : G (proj J K p i) = 0 := by rw [h.same]; exact axes_self n
    have l := vertical (u := u) n (test.self_of_nhds _ m).1
      ((congrArg Prod.fst zi).trans e.symm)
    change (G _).2 ≤ (G _).2 at l
    rw [zi] at l
    exact l
  have cont : Tendsto F (𝓝 i) (𝓝 0) := by
    have e : F i = 0 := by simp [F,G,h.same,u]
    rw [← e]
    exact G.continuous.continuousAt.comp (view_ct h.low)
  by_contra bad
  have freq := (not_eventually.mp bad).mono fun j m => not_not.mp m
  obtain ⟨j,⟨inH,y⟩,blk,off⟩ := ((avoid_thin sp d h.low (P := fun t => t ∈
    interior (body J K p L R)) isOpen_interior freq).and_eventually
      (ok.and (cont.eventually (data.exclusion dc)))).exists
  apply off (blk y).1 (blk y).2
  rw [eq]
  unfold F G
  rw [← interior_axes]
  exact mem_image_of_mem _ inH

theorem product_patch {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {a : α} {b : β} {P Q : α → β → Prop} (p : ∀ᶠ w in 𝓝 (a,b), P w.1 w.2)
    (q : ∀ᶠ w in 𝓝 (a,b), Q w.1 w.2) :
    ∃ V ∈ 𝓝 b, ∀ᶠ j in 𝓝 a, ∀ k ∈ V, P j k ∧ Q j k := by
  have l := p.and q
  rw [nhds_prod_eq] at l
  obtain ⟨U,u,V,v,k⟩ := mem_prod_iff.mp l
  exact ⟨V,v,(eventually_mem_set.mpr u).mono fun i mj j mi => k (show (i,j) ∈ U ×ˢ V from ⟨mj,mi⟩)⟩

theorem cut (sp : Split J K p) (d : SparsePlane J K p)
    (h : Bond J K p i c) (g : ¬ OrdinaryFull J K p i c) (nz : ordinate J K p i ≠ 0)
    (ni : ¬ Corner J K p i) (nc : ¬ Corner J K p c) :
    ∃ V ∈ 𝓝 c, ∀ L R : ℝ, c ∈ Ioo L R → Icc L R ⊆ V →
      (∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p L c) ∧
        proj J K p j ∉ interior (body J K p c R)) →
      Disjoint (interior (body J K p L c)) (interior (body J K p c R)) →
      ∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p L R) := by
  obtain ⟨a,b,m,n,y⟩ := rational_test h.low h.high h.same g
  obtain ⟨V,v,k⟩ := product_patch (P := ConeBound (look J a b) K p m)
    (Q := fun x y => proj J K p x = proj J K p y → proj J K p x ∈ weak J K p (ordinary J K p))
    y (h.patch nz g)
  refine ⟨V ∩ {x | front J K p x},inter_mem v
    (h.high.near tendsto_const_nhds tendsto_id).1,?_⟩
  intro L R mc sub
  refine cut_aux (T := weak J K p (ordinary J K p)) sp d n (a := a) (M := m) h ni nc mc
    (fun _ w => (view_ct (sub w).2).continuousWithinAt) ?_
  filter_upwards [k] with j mj i mi using mj i (sub mi).1

end
end Tame.Slice

end
