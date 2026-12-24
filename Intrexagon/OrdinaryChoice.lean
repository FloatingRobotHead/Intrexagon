module

public import Intrexagon.OrdinaryChoose

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k l r x y z u v L R : ℝ} {A : Pt}

inductive HalfChoice (J : Camera) (K : Knot) (p a b c : ℝ) : Prop
  | forward {i : ℝ} : i ∈ Ico a b → TerminalF J K p .plane (Icc a c) i b → HalfChoice J K p a b c
  | backward {j : ℝ} : j ∈ Ioc b c → TerminalB J K p .plane (Icc a c) b j → HalfChoice J K p a b c
  | free : Skips J K p b → (∀ i ∈ Icc a b, ∀ j ∈ Icc b c, i < j → ¬ ActivePair J K p i j) →
      HalfChoice J K p a b c

theorem OrdArc.skip (h : OrdArc J K p L t R) (la : L ≤ a) (ab : a < b) (br : b ≤ R) (A : Pt) :
    ∃ i ∈ Ioo a b, proj J K p i ≠ A ∧ Skips J K p i := by
  have inc := Ioo_subset_Icc_self.trans (Icc_subset_Icc la br)
  let f := proj J K p
  obtain ⟨z,mz⟩ := nonempty_Ioo.mpr ab
  obtain ⟨x,nx,mx⟩ := ((Split.other h.core.split (h.live z (inc mz)) A).and_eventually
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mz))).exists
  by_contra bad
  have thin : Graph.SparsePlane J K p := by
    by_contra z
    exact bad ⟨x,mx,nx,fun u => (z u).elim⟩
  have conn := isPreconnected_Ioo.image f (h.cont_proj.mono inc)
  have sub : f '' Ioo a b ⊆ {A} ∪ Graph.weak J K p (Graph.ordinary J K p) := by
    rintro _ ⟨i,y,rfl⟩
    by_cases e : f i = A
    · exact Or.inl e
    exact Or.inr (by_contra fun m => bad ⟨i,y,e,fun _ => m⟩)
  have one := Graph.Thin.isolated thin isClosed_singleton conn sub (mem_image_of_mem f mx) nx
  obtain ⟨y,ny,my⟩ := ((Split.other h.core.split (h.live x (inc mx)) (f x)).and_eventually
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mx))).exists
  exact ny (one (mem_image_of_mem f my) (mem_image_of_mem f mx))

theorem QuietAxis.half (q : QuietAxis J K p L t R) (tr : t ≤ R) : QuietAxis J K p L t t :=
  fun i mi j mj => q i (Icc_subset_Icc_right tr mi) j (Icc_subset_Icc_right tr mj)

theorem late_exclusion {G : ℝ → ℝ → Prop} (xt : x < t)
    (avoid : ∀ i ∈ Icc L x, ¬ ∃ᶠ w : ℝ × ℝ in 𝓝 (i,t), G w.1 w.2) :
    ∃ v ∈ Ioo x t, ∀ j ∈ Icc v t, ∀ i ∈ Icc L x, ¬ G i j := by
  have ev : ∀ᶠ j in 𝓝 t, ∀ i ∈ Icc L x, ¬ G i j :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun i mi =>
      (continuous_swap.tendsto (t,i)).eventually (not_frequently.mp (avoid i mi))
  obtain ⟨l,r,⟨lt,tr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨v,m,vt⟩ := exists_between (max_lt xt lt)
  obtain ⟨xv,lv⟩ := max_lt_iff.mp m
  exact ⟨v,⟨xv,vt⟩,fun _ mj => sub ⟨lv.trans_le mj.1,mj.2.trans_lt tr⟩⟩

theorem OrdArc.late (h : OrdArc J K p L t R) (q : QuietAxis J K p L t t)
    (xt : x < t) : ∃ v ∈ Ioo x t, ∀ j ∈ Icc v t, ∀ i ∈ Icc L x, ¬ ActivePair J K p i j := by
  apply late_exclusion xt
  intro i mi f
  have it := mi.2.trans_lt xt
  have g := h.limit mi.1 it h.tr.le f
  exact q _ ⟨mi.1,it.le⟩ _ ⟨h.lt.le,le_rfl⟩ it g g.same

theorem OrdArc.left (h : OrdArc J K p L t R) (q : QuietAxis J K p L t t)
    (xt : x < t) : ∃ l ∈ Ioo (max L x) t, proj J K p l ≠ proj J K p t ∧ HalfChoice J K p L l t := by
  obtain ⟨v,⟨xv,vt⟩,avoid⟩ := h.late q (max_lt h.lt xt)
  by_cases hit : ∃ i ∈ Ioo (max L x) t, ∃ j ∈ Ico v t, i < j ∧ ActivePair J K p i j
  · obtain ⟨i,mi,j,mj,ij,u⟩ := hit
    have li := (max_lt_iff.mp mi.1).1.le
    obtain ⟨a,ma,b,mb,ai,jb,g⟩ := h.expand (D := Icc L t) (Icc_subset_Icc_right h.tr.le) ⟨li,mi.2.le⟩
      ⟨li.trans ij.le,mj.2.le⟩ ij u
    have ab := ai.trans_lt (ij.trans_le jb)
    have z : ActivePair J K p a b := g.imp (fun y => y.active) (fun y => y.pair.active)
    have ne := q a ma b mb ab z
    have bt := mb.2.lt_of_ne fun e => ne (z.same.trans (congrArg _ e))
    rcases g with c|c
    · have xa : max L x < a := lt_of_not_ge fun k =>
        avoid b ⟨mj.1.trans jb,mb.2⟩ a ⟨ma.1,k⟩ z
      exact ⟨a,⟨xa,ab.trans bt⟩,ne,.backward ⟨ab,mb.2⟩ c⟩
    exact ⟨b,⟨mi.1.trans (ij.trans_le jb),bt⟩,z.same.symm.trans_ne ne,
      .forward ⟨ma.1,ab⟩ c⟩
  obtain ⟨l,ml,ne,skip⟩ := h.skip ((le_max_left _ _).trans xv.le) vt h.tr.le (proj J K p t)
  refine ⟨l,⟨xv.trans ml.1,ml.2⟩,ne,.free skip ?_⟩
  intro i mi j mj ij z
  have vj := ml.1.le.trans mj.1
  have xi := lt_of_not_ge (fun a => avoid j ⟨vj,mj.2⟩ i ⟨mi.1,a⟩ z)
  have jt := mj.2.lt_of_ne (fun e => q i ⟨mi.1,mi.2.trans ml.2.le⟩ j
    ⟨mi.1.trans ij.le,mj.2⟩ ij z (z.same.trans (congrArg _ e)))
  exact hit ⟨i,⟨xi,ij.trans jt⟩,j,⟨vj,jt⟩,ij,z⟩

end
end Tame.Level

end
