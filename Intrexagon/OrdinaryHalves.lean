module

public import Intrexagon.OrdinaryGuarded

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j l x y u v w L R : ℝ}
open Flow Turn Stack

theorem OrdArc.track (h : OrdArc J K p L t R) :
    Flow.Track (Chord.image J K p) L t R := h.faithful_track h.core.faithful

def CentralOrder (J : Camera) (K : Knot) (p L t R : ℝ) :=
  OrderedAt (Chord.image J K p '' Icc L t) (Chord.image J K p '' Icc t R) (proj J K p t)

theorem IsolatedAxis.order (q : IsolatedAxis J K p L t R) (h : Target J K p L t R) :
    CentralOrder J K p L t R := by
  rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩ a b
  rw [q i (Icc_subset_Icc_right h.tr.le mi) a,q j (Icc_subset_Icc_left h.lt.le mj) b]

theorem OrdArc.misses_away (h : OrdArc J K p L t R) (sp : Graph.SparsePlane J K p)
    (miss : Missing (StraddleB J K p .plane) L t R) :
    ∀ S, IsPreconnected S → S ⊆ insert (t,t) (faults (Chord.image J K p) L t R) →
    ∀ x ∈ S, x ∈ faults (Chord.image J K p) L t R → proj J K p x.1 ≠ proj J K p t →
      S.Subsingleton ∧ ∃ n : Dir, S ⊆ (closure (aiming (Chord.image J K p) n.val))ᶜ := by
  intro S c inc x xs _ away
  exact h.toTarget.misses_away h.track h.core.split sp miss isClosed_singleton
    (mem_singleton _) (fun _ m _ => h.off _ m) c inc xs away

theorem OrdArc.misses (h : OrdArc J K p L t R) (sp : Graph.SparsePlane J K p)
    (miss : Missing (StraddleB J K p .plane) L t R) (o : CentralOrder J K p L t R) :
    Misses (Chord.image J K p) L t R :=
  fun S c inc x xs a => (h.misses_away sp miss S c inc x xs a fun e =>
    a.2.2.not_ge (o _ (mem_image_of_mem _ (Ico_subset_Icc_self a.1.1))
      _ (mem_image_of_mem _ (Ioc_subset_Icc_self a.1.2)) e (a.2.1.symm.trans e))).2

end
end Tame.Level

end
