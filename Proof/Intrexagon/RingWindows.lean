module

public import Intrexagon.RingChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D K L : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}
variable {O X Y B : Set R3}

structure Side (S O : Set R3) : Prop where
  closed : IsClosed O
  sub : S ⊆ O
  near : ∀ x ∈ O, x ∉ S → O ∈ 𝓝 x

structure Windows (S O V X Y : Set R3) : Prop where
  side : Side S O
  left : IsOpen X
  right : IsOpen Y
  sep : Disjoint X Y
  cover : V ∩ O ⊆ X ∪ Y

theorem Windows.swap (w : Windows S O V X Y) : Windows S O V Y X :=
  ⟨w.side,w.right,w.left,w.sep.symm,by rw [union_comm]; exact w.cover⟩

theorem Windows.cross (w : Windows S O V X Y) (c : IsPreconnected T)
    (i : T ⊆ V) (h : u ∈ T) (p : u ∈ X ∩ O) (k : v ∈ T) (q : v ∈ Y) :
    (T ∩ S ∩ X).Nonempty := by
  obtain ⟨z,b,⟨e,f⟩,m|m⟩ := isPreconnected_closed_iff.mp c _ _
    (w.side.closed.inter w.right.isClosed_compl) (isClosed_closure.union w.left.isClosed_compl)
    (show T ⊆ (O ∩ Yᶜ) ∪ (closure Oᶜ ∪ Xᶜ) by
      intro z _
      by_cases h : z ∈ X
      · by_cases j : z ∈ O
        · exact Or.inl ⟨j,disjoint_left.mp w.sep h⟩
        exact Or.inr (Or.inl (subset_closure j))
      exact Or.inr (Or.inr h))
    ⟨u,h,p.2,disjoint_left.mp w.sep p.1⟩ ⟨v,k,Or.inr (disjoint_right.mp w.sep q)⟩
  · refine ⟨z,⟨b,?_⟩,(w.cover ⟨i b,e⟩).resolve_right f⟩
    by_contra n
    obtain ⟨_,s,t⟩ := mem_closure_iff_nhds.mp m O (w.side.near z e n)
    exact t s
  exact (m ((w.cover ⟨i b,e⟩).resolve_right f)).elim

theorem Side.whole (w : Side S O) (c : IsPreconnected D) (n : Disjoint D S)
    (m : (D ∩ O).Nonempty) : D ⊆ O := by
  refine fills c m (inter_subset_left.trans w.closed.closure_eq.subset) ?_
  exact fun z k => mem_nhdsWithin_of_mem_nhds (w.near z k.2 (disjoint_left.mp n k.1))

theorem Windows.inside (w : Windows S O V X Y) (i : T ⊆ V) (q : Gap T S X Y d e a b) :
    Disjoint (between e b) O := by
  rw [disjoint_left]
  intro z m k
  have p := q.ends
  have g : belt e b ⊆ O := by
    rw [← p.full]
    exact closure_minimal (w.side.whole p.connected q.clear ⟨z,m,k⟩) w.side.closed
  have c : IsPreconnected (belt e b) := p.full ▸ p.connected.closure
  have l := (subset_inter ((inter_subset_left.trans q.left.right).trans i) g).trans w.cover
  obtain ⟨x,h⟩ := loop_nonempty q.left.a.loop
  obtain ⟨y,j⟩ := loop_nonempty q.right.a.loop
  rcases c.subset_or_subset w.left w.right w.sep l with f|f
  · exact disjoint_left.mp w.sep (f (And.symm (p.swap.rim j))) (q.finish j).2
  exact disjoint_left.mp w.sep (q.start h).2 (f (p.rim h))

theorem Windows.ring (w : Windows S O V X Y) (i : T ⊆ V) (j : L ⊆ S ∩ T)
    (l : Loop L) : L ⊆ X ∨ L ⊆ Y :=
  (loop_connected l).subset_or_subset w.left w.right w.sep
    (fun _ m => w.cover ⟨i (j m).2,w.side.sub (j m).1⟩)

theorem Windows.gap (w : Windows S O V X Y) (p : Cyclic K) (c : IsClosed K)
    (s : Through K S x y) (t : Through K T u v) (k : Disjoint (S ∩ T) K)
    (o : IsOpen U) (l : T ⊆ U) (g : IsOpen V) (a0 : U ⊆ V) (r : Room S (S ∩ U) V x y)
    (h : u ∈ X ∩ O) (m : v ∈ Y ∩ O) :
    ∃ B C d e a b, Through K B u v ∧ B ⊆ V ∧ S ∩ B ⊆ S ∩ U ∧ Disjoint (S ∩ B) K ∧
      Rings (S ∩ B) C ∧ Essential S C x y ∧ Gap B S X Y d e a b ∧
      seam d ∈ C ∧ seam a ∈ C := by
  obtain ⟨B,C,q,i,j,n,f,r',t'⟩ := clean_rings p c s t k o l g a0 r
  have x0 := w.cross q.round.connected i q.first.sheet h q.last.sheet m.1
  have y0 := w.swap.cross q.round.connected i q.last.sheet m q.first.sheet h.1
  have al (L) (m : L ∈ C) := w.ring i (f.sub m) (f.loops _ m)
  rw [inter_comm] at f n
  obtain ⟨d,e,a,b,v0,lh,rh⟩ := choose_gap f t' q n al w.sep x0 y0
  rw [inter_comm] at f n
  exact ⟨B,C,d,e,a,b,q,i,j,n,f,r',v0,lh,rh⟩

end
end Tame.Cut

end
