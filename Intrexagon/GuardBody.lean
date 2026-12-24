module

public import Intrexagon.ExteriorGuard
public import Intrexagon.SlopingInterior

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {A b C e p L t R i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot}
variable {Y : Set ℝ} {x y z a d l r : ℝ}

theorem back_body (J : Camera) (K : Knot) (p l r : ℝ) :
    body J K.back (-p) (backwards r) (backwards l) = body J K p l r := by
  have e : proj J K.back (-p) = proj J K p ∘ backwards := funext (reverse_proj J K p)
  unfold body
  rw [e,image_comp,back_icc]

theorem StraddleF.ordinary (h : StraddleF J K p .plane a b) (n : ordinate J K p b ≠ 0) :
    OrdinaryFull J K p a b := by
  have r := StraddleB.ordinary h ((back_ordinate J K p b).trans_ne n)
  simpa only [back_twice,neg_neg,back_back] using ordinary_back r

theorem OrdinaryData.bounds (h : OrdinaryData J K p L t R A b C f P Q F) :
    L ≤ A ∧ C ≤ R := by
  rcases h.endpoints with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨le_rfl,h.target.tr.le⟩
  exact ⟨h.target.lt.le,le_rfl⟩

theorem OrdinaryData.live (h : OrdinaryData J K p L t R A b C f P Q F)
    (x) (m : x ∈ Icc A C) : front J K p x :=
  h.target.live _ (Icc_subset_Icc h.bounds.1 h.bounds.2 m)

theorem OrdinaryData.short (h : OrdinaryData J K p L t R A b C f P Q F)
    (m : l ∈ Icc A C) (n : r ∈ Icc A C) : r < l+1 :=
  h.target.small (h.bounds.1.trans m.1) (n.2.trans h.bounds.2)

theorem GuardAt.zone (h : GuardAt J K p A b C P Q Y) :
    ∃ l r, l < r ∧ P \ Y = Ioo l r ∧ (l = b ∨ r = b) := by
  cases h with
  | @forward a m _ =>
    refine ⟨a,b,m.2,?_,Or.inr rfl⟩
    ext x
    simp only [Set.mem_sdiff,mem_Ico,mem_Icc,mem_Ioo]
    exact ⟨fun q => ⟨lt_of_not_ge (fun l => q.2 ⟨q.1.1,l⟩),q.1.2⟩,
      fun q => ⟨⟨m.1.trans q.1.le,q.2⟩,fun y => q.1.not_ge y.2⟩⟩
  | @backward d _ m _ _ _ =>
    refine ⟨b,d,m.1,?_,Or.inl rfl⟩
    ext x
    simp only [Set.mem_sdiff,mem_Ioc,mem_Icc,mem_Ioo]
    exact ⟨fun q => ⟨q.1.1,lt_of_not_ge (fun l => q.2 ⟨l,q.1.2⟩)⟩,
      fun q => ⟨⟨q.1,q.2.le.trans m.2⟩,fun y => q.2.not_ge y.1⟩⟩

theorem GuardAt.opened (h : GuardAt J K p A b C P Q Y) : IsOpen (P \ Y) := by
  obtain ⟨_,_,_,e,_⟩ := h.zone
  rw [e]
  exact isOpen_Ioo

theorem GuardAt.protect (g : GuardAt J K p A b C P Q Y)
    (h : OrdinaryData J K p L t R A b C f P Q F) (n : ordinate J K p b ≠ 0)
    (lr : l < r) (inc : Icc l r ⊆ insert b (P \ Y)) (mj : j ∈ Q)
    (above : ∀ i ∈ Icc l r, alt J K p j < alt J K p i) :
    proj J K p j ∉ interior (body J K p l r) := by
  have all : insert b P ⊆ Icc A C := insert_subset (Ioo_subset_Icc_self h.frame.cut) h.frame.tk.first
  have sub : Icc l r ⊆ Icc A C := inc.trans ((insert_subset_insert sdiff_subset).trans all)
  have live := fun x m => h.live x (sub m)
  have d := h.frame.tk.last mj
  have pj := (d.2.trans h.bounds.2).trans_lt h.target.rp
  have jp := h.target.pl.trans_le (add_le_add_left (h.bounds.1.trans d.1) _)
  have ml := inc (left_mem_Icc.mpr lr.le)
  have mr := inc (right_mem_Icc.mpr lr.le)
  have v := h.survey
  cases g with
  | @forward a m q =>
    have F : StraddleF J K p .plane a b := q.pair.active
    have al : a ≤ l := by
      rcases ml with e|⟨u,z⟩
      · exact m.2.le.trans_eq e.symm
      exact le_of_not_gt (fun y => z ⟨u.1,y.le⟩)
    have rb : r ≤ b := mr.elim (fun y => y.le) (fun y => y.1.2.le)
    have pa := h.target.pl.trans_le (add_le_add_left (h.bounds.1.trans m.1) _)
    have sep : SeparateLevels J K p .plane b j :=
      fun y => (n (y.1.resolve_right (by intro e; cases e))).elim
    exact (F.bond.exclusion (F.ordinary n) v.lines v.absent al lr rb mj.1 pj pa
      live (h.live _ d) above sep).self_of_nhds
  | @backward k D m q _ _ =>
    have bl : b ≤ l := ml.elim (fun y => y.ge) (fun y => y.1.1.le)
    have rk : r ≤ k := by
      rcases mr with e|⟨u,z⟩
      · exact e.le.trans m.1.le
      exact le_of_not_gt (fun y => z ⟨y.le,u.2⟩)
    have pk := (m.2.trans h.bounds.2).trans_lt h.target.rp
    rw [← back_body,← proj_backwards]
    have f := q.active.bond.back
    have B := ordinary_back (q.active.ordinary n)
    have sep : SeparateLevels J K.back (-p) .plane (backwards b) (backwards j) :=
      fun y => ((back_ordinate J K p b).trans_ne n (y.1.resolve_right (by intro e; cases e))).elim
    have up := back_lt_neg.mpr jp
    have pu := neg_lt_back_add.mpr pk
    have fj : front J K.back (-p) (backwards j) := by rw [front,back_ray]; exact h.live j d
    have high : ∀ i ∈ Icc (backwards r) (backwards l),
        alt J K.back (-p) (backwards j) < alt J K.back (-p) i := by
      intro i hi
      have y := above (backwards i) (by rw [← back_icc]; exact mem_image_of_mem _ hi)
      rw [← back_back i,alt,alt,back_ray,back_ray]
      exact y
    exact (f.exclusion B v.back.lines v.back.absent (sub_le_sub_left rk _)
      (sub_lt_sub_left lr _) (sub_le_sub_left bl _) (sub_lt_sub_left mj.2 _) up pu
      (back_live live) fj high sep).self_of_nhds

end
end Tame.Level

end
