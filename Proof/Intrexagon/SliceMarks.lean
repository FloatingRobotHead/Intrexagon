module

public import Intrexagon.SliceFrame
public import Intrexagon.ContactPatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {A B : Set Pt} {z q d u v : Pt} {m s x y r : ℝ}

variable {a b : ℚ} {J : Camera} {K : Knot} {p i j L c R : ℝ} {T : Set Pt}

theorem away (sp : Split J K p) (d : Thin T) (f : front J K p i) :
    ∃ᶠ j in 𝓝 i, proj J K p j ∉ T := by
  by_contra bad
  obtain ⟨x,y,⟨xi,iy⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((f.near tendsto_const_nhds tendsto_id).1.and (not_frequently.mp bad))
  have v (t) (m : t ∈ Ioo x y) : front J K p t := (k m).1
  have h := isPreconnected_Ioo.image (proj J K p) (fun t m =>
    (view_ct (v t m)).continuousWithinAt)
  have q := d.disconnected _ (show proj J K p '' Ioo x y ⊆ T from by
    rintro _ ⟨t,m,rfl⟩
    exact not_not.mp (k m).2) h
  obtain ⟨a,xa,ai⟩ := exists_rat_btwn xi
  obtain ⟨b,ab,bi⟩ := exists_rat_btwn (lt_min ai (lt_add_one (a:ℝ)))
  have ma : (a:ℝ) ∈ Ioo x y := ⟨xa,ai.trans iy⟩
  have mb : (b:ℝ) ∈ Ioo x y := ⟨xa.trans ab,(bi.trans_le (min_le_left _ _)).trans iy⟩
  exact sp a b ab (bi.trans_le (min_le_right _ _)) (v _ ma) (v _ mb)
    (q (mem_image_of_mem _ ma) (mem_image_of_mem _ mb))

theorem avoid_thin (sp : Split J K p) (d : Thin T) (f : front J K p i)
    {P : Pt → Prop} (op : IsOpen {t | P t}) (v : ∃ᶠ j in 𝓝 i, P (proj J K p j)) :
    ∃ᶠ j in 𝓝 i, P (proj J K p j) ∧ proj J K p j ∉ T := by
  refine frequently_iff.mpr ?_
  intro V hv
  obtain ⟨U,s,o,m⟩ := mem_nhds_iff.mp hv
  obtain ⟨t,p,e,l⟩ := (v.and_eventually ((f.near tendsto_const_nhds tendsto_id).1.and
    (o.eventually_mem m))).exists
  have ft : front J K _ t := e
  obtain ⟨j,k,h,y⟩ := ((away sp d ft).and_eventually
    (((view_ct ft).eventually (op.eventually_mem p)).and (o.eventually_mem l))).exists
  exact ⟨j,s y,h,k⟩

theorem upper_data (n : (b:ℝ) ≠ 0) (e : proj J K p c = u)
    (v : Icc L R ∈ 𝓝 c) (nc : ¬ Corner J K p c)
    (s : A = (axes a b n u ∘ proj J K p) '' Icc L R) :
    (∃ t ∈ A, 0 < t.1) ∧ (∃ t ∈ A, t.1 < 0) ∧
    (∀ m : ℚ, ∃ t ∈ A, t.2 < (m:ℝ) * t.1) := by
  subst A
  refine ⟨?_,?_,?_⟩
  · obtain ⟨j,l,jm⟩ := ((swing nc e a b n (-1) 0 (by norm_num)).and_eventually v).exists
    refine ⟨_,mem_image_of_mem _ jm,?_⟩
    simpa [form_apply] using l
  · obtain ⟨j,l,jm⟩ := ((swing nc e a b n 1 0 (by norm_num)).and_eventually v).exists
    refine ⟨_,mem_image_of_mem _ jm,?_⟩
    simpa [form_apply] using l
  intro s
  obtain ⟨j,l,jm⟩ := ((swing nc e a b n (-s) 1 (by norm_num)).and_eventually v).exists
  refine ⟨_,mem_image_of_mem _ jm,?_⟩
  simp only [form_apply,Rat.cast_neg,Rat.cast_one,one_mul] at l
  simp only [Function.comp_apply]
  linarith only [l]

theorem branch_data (n : (b:ℝ) ≠ 0) (e : proj J K p c = u)
    (cv : ContinuousOn (proj J K p) (Icc L R)) (m : c ∈ Icc L R) :
    Branch ((axes a b n u ∘ proj J K p) '' Icc L R) :=
  ⟨⟨c,m,by rw [Function.comp_apply,e,axes_self]⟩,isPreconnected_Icc.image _
    ((axes _ _ _ _).continuous.comp_continuousOn cv)⟩

theorem under_data (sp : Split J K p) (d : Thin T) (n : (b:ℝ) ≠ 0)
    (f : front J K p i) (e : proj J K p i = u) (nc : ¬ Corner J K p i)
    (ok : ∀ᶠ j in 𝓝 i, proj J K p j ∉ T →
      Blocks A (axes a b n u (proj J K p j)) ∧ Blocks B (axes a b n u (proj J K p j))) :
    ∀ r > 0, ∀ m : ℚ, ∃ z : Pt,
      Blocks A z ∧ Blocks B z ∧ |z.1| < r ∧ (m:ℝ) * z.1 < z.2 := by
  intro r h m
  have freq := swing nc e a b n m (-1) (by norm_num)
  have op : IsOpen {t | form m (-1:ℚ) (axes a b n u t) < 0} := by
    simp only [form_apply]
    exact isOpen_lt (by fun_prop) continuous_const
  have cv := ((axes a b n u).continuous.continuousAt.comp (view_ct f)).fst.abs
  have l : ∀ᶠ j in 𝓝 i, |(axes a b n u (proj J K p j)).1| < r := by
    exact cv.eventually (gt_mem_nhds (by simpa only [Function.comp_apply,e,axes_self,
      Prod.fst_zero,abs_zero] using h : |((axes a b n u ∘ proj J K p) i).1| < r))
  obtain ⟨j,⟨y,t⟩,k,g⟩ := ((avoid_thin sp d f op freq).and_eventually (ok.and l)).exists
  refine ⟨_,(k t).1,(k t).2,g,?_⟩
  simp only [form_apply,Rat.cast_neg,Rat.cast_one] at y
  linarith only [y]

end
end Tame.Slice

end
