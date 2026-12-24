module

public import Intrexagon.LateCorner
public import Intrexagon.SliceCut

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {P D B V : Set ℝ} {v : Z}

variable (h : PreparedPair J K p L l t r R f) (q : ShortOrdinary J K p L a l t r R)
  (o : Tail J K p l t x r)
include h q o

theorem PreparedPair.late :
    ∀ᶠ c in 𝓝 r, LowVisit J K p x c r → Late J K p L a l t x c r R f := by
  have n := (o.clear _ (right_mem_Icc.mpr o.bound.2.le)).1
  have s := h.read _ (.inr rfl) n
  have ma := q.frame.exterior (.inl ⟨q.la,q.al⟩)
  have m : a ∈ BelowLeft J K p L l r :=
    ⟨⟨q.la,q.al⟩,q.active.bond.same,q.active.bond.lt.le⟩
  filter_upwards [q.above_left n] with c y v
  have mc := q.frame.pieces.first ⟨q.lt.trans (o.bound.1.trans v.1.1),v.1.2⟩
  exact ⟨h.jointData (q.distinct_ordinary (.inr n)) (.inr rfl) n,q,o,v,y _ m,
    (s _ ma (.inr q.active.bond.same)).self_of_nhdsWithin ma,
    (s _ mc (.inr v.2.1)).self_of_nhdsWithin mc⟩

theorem PreparedPair.late_removal (no : ¬ Replaces J K p L l t x r R) :
    ∀ᶠ c in 𝓝 r, LowVisit J K p x c r → Removable f L l r R c := by
  by_contra bad
  let P (c : ℝ) := ¬ Removable f L l r R c ∧ Late J K p L a l t x c r R f
  have many : ∃ᶠ i in 𝓝 r, P i ∧ LowVisit J K p x i r ∧ Unspanned J K p l i r := by
    refine ((not_eventually.mp bad).and_eventually (h.late q o)).mono ?_
    intro i m
    obtain ⟨v,g⟩ := not_imp.mp m.1
    have k := m.2 v
    exact ⟨⟨g,k⟩,v,Classical.byContradiction fun y => g (k.spanned y)⟩
  obtain ⟨i,⟨fi,ki⟩,_,_,later⟩ := o.two_visits q no many
  obtain ⟨c,⟨fc,kc⟩,_,_,prior,b,y,guard⟩ := later.exists
  have test := prior.weak
  obtain ⟨D,d,check⟩ := Slice.cut h.survey.split
    h.dust.sparse test.1 test.2 (o.clear i (Ioo_subset_Icc_self ki.low.1)).1
    (fun n => fi (ki.corner n)) (fun n => fc (kc.corner n))
  obtain ⟨V,v,g⟩ := kc.window
  obtain ⟨A,B,m,s,_,miss⟩ := guard.shorten prior q.frame.left.le (V ∩ D) (inter_mem v d)
  by_cases z : (interior (body J K p A c) ∩ interior (body J K p c B)).Nonempty
  · exact fc (kc.overlap guard m (fun _ n => ⟨(s n).1.1,(s n).2⟩) g z)
  have a0 := check _ _ m (fun _ n => (s n).1.2) miss
    (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp z))
  exact fc (kc.by_prior prior m (fun _ n => (s n).1.1) g (a0.filter_mono nhdsWithin_le_nhds))

end
end Tame.Level

end
