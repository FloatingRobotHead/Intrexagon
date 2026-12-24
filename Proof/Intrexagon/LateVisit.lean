module

public import Intrexagon.LowerCone
public import Intrexagon.OrderedVisits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c i j x y z L l r R : ℝ} {f g : ℝ → Strip}
  {P Q B V : Set ℝ} {u v : Z} {H : Set Z}

structure Late (J : Camera) (K : Knot) (p L a l t x c r R : ℝ) (f : ℝ → Strip) : Prop where
  data : JointData J K p L l t r R r f
  short : ShortOrdinary J K p L a l t r R
  tail : Tail J K p l t x r
  low : LowVisit J K p x c r
  bound : alt J K p a < alt J K p c
  start : f a = Chord.image J K p a
  ret : f c = Chord.image J K p c

variable (h : Late J K p L a l t x c r R f)
include h

theorem Late.mid : c ∈ Ioo l r :=
  ⟨h.short.lt.trans (h.tail.bound.1.trans h.low.1.1),h.low.1.2⟩

theorem Late.al : a ∈ Ico L l := by
  refine ⟨h.short.la,h.short.al.lt_of_ne ?_⟩
  intro e
  exact (h.tail.clear _ (right_mem_Icc.mpr h.tail.bound.2.le)).2
    (h.short.active.bond.same.symm.trans (congrArg _ e))

theorem Late.finish : f r = Chord.image J K p r :=
  h.data.original.here ⟨h.data.joint.mem,rfl⟩

theorem Late.thick (mc : c ∈ Ioo i j) (s : Icc i j ⊆ Icc L R) :
    (interior (body J K p i j)).Nonempty := by
  have m : a ∈ BelowLeft J K p L l r := ⟨Ico_subset_Icc_self h.al,h.short.active.bond.same,
    h.short.active.bond.lt.le⟩
  have b := h.tail.early_left h.short h.low _ m h.bound
  have l0 := mc.1.trans mc.2
  exact h.data.dust.thick h.data.survey.lines b.1
    (h.tail.clear _ (Ioo_subset_Icc_self h.low.1)).1 b.2 mc
    (h.short.tgt.small (s (left_mem_Icc.mpr l0.le)).1 (s (right_mem_Icc.mpr l0.le)).2)
    (fun _ m => h.short.tgt.live _ (s m))

theorem Late.window : ∃ V ∈ 𝓝 c, V ⊆ Ioo l r ∧ ∀ j ∈ wings L l r R,
    proj J K p j = proj J K p r → alt J K p j < alt J K p c →
      ∀ i ∈ V, alt J K p j < alt J K p i := by
  have no : c ∉ closure (wings L l r R) := fun ci =>
    (closed_wings ci).elim (fun z => h.mid.1.not_ge z.2) (fun z => h.mid.2.not_ge z.1)
  obtain ⟨ρ,pos,gap⟩ := free_window h.short.frame.pieces h.mid no
  have fc := h.short.tgt.live _ (h.short.frame.pieces.first h.mid)
  refine ⟨Ioo l r ∩ {i | alt J K p c - ρ < alt J K p i},
    inter_mem (isOpen_Ioo.mem_nhds h.mid) ((alt_ct fc).eventually (lt_mem_nhds
      (sub_lt_self _ pos))),inter_subset_left,?_⟩
  intro j mj e l i mi
  have v : dist (proj J K p j) (proj J K p c) < ρ := by rwa [e,h.low.2.1,dist_self]
  exact (gap _ mj v (l.trans (lt_add_of_pos_right _ pos)).le).trans mi.2

theorem Late.removable {O : Set Z} (op : IsOpen O) (subO : O ⊆ H)
    (sep : ∀ u, Separates H O u)
    (near : ∀ᶠ j in 𝓝 c, proj J K p j ∈ H)
    (plan : TwoWays J K p L l c r R H O) : Removable f L l r R c := by
  have e : (f c).2 = (f r).2 := by rw [h.ret,h.finish]; exact h.low.2.1
  have ec : c ∈ visits f (Icc L R) (f r).2 := ⟨h.data.frame.pieces.first h.mid,e⟩
  have oc := h.data.original.view ec
  unfold SameView at oc
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (isOpen_Ioo.mem_nhds h.mid)
    h.data.frame.pieces.first)] at oc
  exact h.data.lower_cone h.mid e (by rw [h.ret,h.finish]; exact h.low.2.2) h.al
    (by rw [h.start,h.finish]; exact h.short.active.bond.same)
    (by rw [h.start,h.ret]; exact h.bound) (sep _) op subO
    ((oc.and near).mono fun j y => y.1.symm ▸ y.2) plan

omit h in
def Room (J : Camera) (K : Knot) (p L l c r R : ℝ) (V : Set ℝ) :=
  V ⊆ Ioo l r ∧ ∀ j ∈ wings L l r R, proj J K p j = proj J K p r →
    alt J K p j < alt J K p c → ∀ i ∈ V, alt J K p j < alt J K p i

omit h in
theorem Room.guard (g : Room J K p L l c r R V) (s : Icc i j ⊆ V)
    (q : GermCover J K p P Q) (ij : i < j) (m : Icc i j ⊆ P) (a : B ⊆ Q)
    (b : B ⊆ wings L l r R) : ProtectedHits J K p B c r (interior (body J K p i j)) :=
  fun x mx e l => q _ _ ij m x (a mx) (fun _ t => g.2 x (b mx) e l _ (s t))

theorem Late.whole (mc : c ∈ Ioo i j) (s : Icc i j ⊆ V) (g : Room J K p L l c r R V)
    (left : ProtectedHits J K p (Ico L l) c r (interior (body J K p i j)) ∨
      EscapeLeft J K p L l c r R (body J K p i j)) : Removable f L l r R c := by
  have right := h.short.guard_right (h.tail.clear _ (right_mem_Icc.mpr h.tail.bound.2.le)).1
  have big := h.thick mc ((s.trans g.1).trans h.short.frame.pieces.first)
  exact h.removable isOpen_interior interior_subset (tight_hull_side (convex_convexHull ℝ _) big)
    ((eventually_mem_set.mpr (Icc_mem_nhds mc.1 mc.2)).mono fun _ m => in_body _ _ _ m)
    ⟨g.guard s right (mc.1.trans mc.2) ((s.trans g.1).trans Ioo_subset_Icc_self)
      Subset.rfl subset_union_right,left⟩

theorem Late.spanned (n : ¬ Unspanned J K p l c r) : Removable f L l r R c := by
  obtain ⟨V,v,g⟩ := h.window
  change Room J K p L l c r R V at g
  obtain ⟨b,y,_,m,_,e⟩ := h.tail.spanned h.short h.low.1 n
  obtain ⟨i,j,_,mem,inc⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem v (isOpen_Ioo.mem_nhds m))
  have ⟨ic,cj⟩ := Icc_mem_nhds_iff.mp mem
  have t := inc.trans inter_subset_left
  exact h.whole ⟨ic,cj⟩ t g (.inl (g.guard t e (ic.trans cj)
    ((inc.trans inter_subset_right).trans Ioo_subset_Icc_self) subset_union_left subset_union_left))

end
end Tame.Level

end
