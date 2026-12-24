module

public import Intrexagon.ThinViewing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Filter Topology Set Turn
noncomputable section

variable {k g : ℝ → Strip} {P Q I : Set ℝ} {L l t u R : ℝ}

theorem WholeBefore.transfer (h : WholeBefore k P Q) (e : EqOn k g I)
    (p : P ⊆ I) (q : Q ⊆ I) : WholeBefore g P Q := by
  intro i hi j hj
  rw [← e (p hi),← e (q hj)]
  exact h i hi j hj

theorem EitherOrder.transfer (h : EitherOrder k P Q) (e : EqOn k g I)
    (p : P ⊆ I) (q : Q ⊆ I) : EitherOrder g P Q :=
  h.imp (fun z => z.transfer e p q) (fun z => z.transfer e q p)

theorem CutOrder.transfer (h : CutOrder k L l t u R) (e : EqOn k g (Icc L R))
    (ll : L < l) (lt : l < t) (tu : t < u) (ur : u < R) : CutOrder g L l t u R := by
  have left : Icc L l ⊆ Icc L R := Icc_subset_Icc le_rfl (lt.trans (tu.trans ur)).le
  have right : Icc u R ⊆ Icc L R := Icc_subset_Icc (ll.trans (lt.trans tu)).le le_rfl
  rcases h with ⟨P,Q,a,b,d,z,x,y,m⟩ | f
  · have outer : P ∪ Q ⊆ Icc L R := d ▸ union_subset left right
    have p : P ⊆ Icc L R := subset_union_left.trans outer
    have q : Q ⊆ Icc L R := subset_union_right.trans outer
    have c : Icc l u ⊆ Icc L R := Icc_subset_Icc ll.le ur.le
    exact Or.inl ⟨P,Q,a,b,d,z,x.transfer e p c,y.transfer e c q,m.transfer e p q⟩
  exact Or.inr ⟨f.halves.transfer e (Icc_subset_Icc le_rfl (tu.trans ur).le)
      (Icc_subset_Icc (ll.trans lt).le le_rfl),
    f.left.transfer e left (Icc_subset_Icc ll.le (tu.trans ur).le),
    f.right.transfer e (Icc_subset_Icc (ll.trans lt).le ur.le) right⟩

theorem CanOrder.transfer (h : CanOrder k L t R) (e : EqOn k g (Icc L R))
    (lt : L < t) (tr : t < R) : CanOrder g L t R := by
  intro δ pos
  let ε := min δ (min (t-L) (R-t))
  have ep : 0 < ε := lt_min pos (lt_min (sub_pos.mpr lt) (sub_pos.mpr tr))
  have small : ε ≤ δ := min_le_left _ _
  obtain ⟨l,⟨x,y⟩,u,⟨w,z⟩,M,pl,m,q⟩ := h ε ep
  have left : ε ≤ t-L := (min_le_right _ _).trans (min_le_left _ _)
  have right : ε ≤ R-t := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨l,⟨by linarith,y⟩,u,⟨w,by linarith⟩,M,pl,fun i => (m i).trans_le small,
    q.transfer (fun _ hi => congrArg M (e hi)) (by linarith) y w (by linarith)⟩

end
end Tame.Stack

namespace Tame.Chord
open Filter Topology Set Turn Stack Placed Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p L t R : ℝ}

theorem Split.box (s : Split J K p) (h : Faithful J) (lt : L < t) (tr : t < R)
    (short : R < L+1) (live : ∀ i ∈ Icc L R, front J K p i)
    (cuts : CanOrder (image J K p) L t R) : View.BoxAt K t := by
  obtain ⟨H,hH,e⟩ := chart h (lt.trans tr).le live
  have eq : EqOn (trace H K) (image J K p) (Icc L R) := fun _ hi => e _ hi
  have localArc : LocalArc H K L t R := by
    refine ⟨hH,lt,tr,short,?_⟩
    intro i hi j hj ij a b
    rw [eq hi] at a
    rw [eq hj] at b
    obtain ⟨w,hw,n⟩ := s.thin short live _ i hi j hj ij a b
    refine ⟨w,hw,?_⟩
    rwa [eq ⟨hi.1.trans hw.1.le,hw.2.le.trans hj.2⟩]
  exact localArc.box (cuts.transfer eq.symm lt tr)

end
end Tame.Chord

end
