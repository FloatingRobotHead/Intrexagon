module

public import Intrexagon.RightRemote

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b i j k x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem flat_on_left (z : h r = 0) (lr : l < r)
    (n : ∀ s, ¬ Facing (orients s h) (Ioo l r) r) :
    ∃ x < r, ∀ i ∈ Icc x r, h i = 0 := by
  have pos := not_frequently.mp (n true)
  have neg := not_frequently.mp (n false)
  obtain ⟨a,b,⟨ar,rb⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((pos.and neg).and (Ioi_mem_nhds lr))
  obtain ⟨x,ax,xr⟩ := exists_between ar
  refine ⟨x,xr,?_⟩
  rintro i ⟨xi,ir⟩
  rcases ir.eq_or_lt with eq|lt
  · rwa [eq]
  obtain ⟨⟨p,q⟩,m⟩ := inc (show i ∈ Ioo a b from ⟨ax.trans_le xi,lt.trans rb⟩)
  exact le_antisymm (not_lt.mp fun y => p ⟨⟨m,lt⟩,y⟩)
    (not_lt.mp fun y => q ⟨⟨m,lt⟩,neg_pos.mpr y⟩)

theorem both_first (v : t ∈ bothSet h) : Full h t i :=
  ⟨.inl v.2.1,.inl ((plus_neg h t).mpr v.2.2)⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.upper (eq : proj J K p l = proj J K p r) :
    UpperCut J K p L l t :=
  q.coincidence q.nq ((congrArg Prod.snd eq).trans q.eq) eq

theorem AtRight.central_level (eq : proj J K p l = proj J K p r) : k = 0 :=
  q.eq.symm.trans ((congrArg Prod.snd eq.symm).trans ((q.upper eq).on q.arc.v))

theorem AtRight.higher (eq : proj J K p l = proj J K p r) : Bond J K p t r := by
  have same := (q.upper eq).bond.same.trans eq
  have m : r ∈ Icc r R := left_mem_Icc.mpr q.frame.right.le
  have hi := q.tgt.live r q.frame.cuts.2
  have lo := on_front q.arc.v.mark
  refine ⟨lo,hi,same,?_⟩
  have ne := q.tgt.diff_alt q.arc.v.faithful q.tgt.lt.le q.tr q.frame.right.le same
  exact ne.lt_or_gt.resolve_right fun gt =>
    q.no_center q.nq ((congrArg Prod.snd same).trans q.eq) (.inr m) ⟨hi,lo,same.symm,gt⟩ rfl

theorem AtRight.flat_mate (eq : proj J K p l = proj J K p r)
    (n : ∀ s, ¬ Facing (orients s (level J K p k)) (Ioo l r) r) :
    Flat (level J K p k) r := by
  obtain ⟨x,xr,w⟩ := flat_on_left (q.active.bond.high.level_iff.mpr q.eq) q.frame.gap n
  have b := q.higher eq
  rw [q.central_level eq,level_zero] at w ⊢
  have h := q.arc.v.clean.distinct q.arc.v.mark (q.arc.v.mate b.high b.same.symm)
    (by rw [← on_alt q.arc.v.mark]; exact b.lt.ne) (mem_insert _ _)
  by_contra bad
  exact h (.inr (.inr ⟨show ∃ᶠ i in 𝓝 r, signal J K p i ≠ 0 by
    exact fun g => bad (g.mono fun _ hh => not_not.mp hh),.inr ⟨x,xr,w⟩⟩))

theorem AtRight.recurs (eq : proj J K p l = proj J K p r) (s : Bool) :
    Recurs (orients s (level J K p k)) L t R := by
  obtain ⟨_,a,b⟩ := (q.distinct.resolve_left (fun n => n eq)).resolve_left
    (fun z => z.2 (q.nq (q.central_level eq)))
  rw [q.central_level eq,level_zero]
  cases s
  · exact b
  exact a

theorem AtRight.center_both (eq : proj J K p l = proj J K p r) :
    t ∈ bothSet (level J K p k) := by
  have h := q.central_level eq
  rw [h,level_zero]
  exact q.nq h

theorem AtRight.early_rule (eq : proj J K p l = proj J K p r)
    (w : Seen (level J K p k) s l t) :
    OpenRule J K p k (Ioo l t) (Ico L l) s := by
  intro i mi j mj b y u
  obtain ⟨x,m,v⟩ := w
  have f := (q.upper eq).bond
  have g := q.tgt.interlace mj.1 mj.2 mi.1 mi.2 q.tgt.tr.le b f
  have e : ordinate J K p l = k := (congrArg Prod.snd eq).trans q.eq
  obtain ⟨_,ch⟩ := q.chosen
  exact q.sur.absent (ch.full_guard (f.link b g.order e y)
    (both_first (q.center_both eq)) u m v)

theorem AtRight.center_rule (eq : proj J K p l = proj J K p r)
    (w : Seen (level J K p k) s t r) :
    OpenRule J K p k (Ioo t r) (Ioc r R) s := by
  intro i mi j mj b y u
  obtain ⟨x,m,v⟩ := w.turn
  have f := q.higher eq
  have g := q.tgt.interlace q.tgt.lt.le mi.1 mi.2 mj.1 mj.2 f b
  obtain ⟨_,ch⟩ := q.chosen
  have lk := f.back.link b.back g.reverse.order ((back_ordinate _ _ _ _).trans q.eq)
    ((back_ordinate _ _ _ _).trans y)
  exact q.sur.back.absent (ch.back.full_guard lk
    (turned_full (both_first (q.center_both eq))) u.back m v)

end
end Tame.Level

end
