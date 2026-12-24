module

public import Intrexagon.RingGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {u v z w : R3}

structure Ends (S : Set R3) (d e a b : Plane → R3) : Prop where
  left : Divide S d e
  right : Divide S a b
  sep : Disjoint (panel d) (panel a)

abbrev belt (e b : Plane → R3) := panel e ∩ panel b
abbrev between (e b : Plane → R3) := face e ∩ face b

theorem Gap.ends (g : Gap S T U V d e a b) : Ends S d e a b := ⟨g.left,g.right,g.sep⟩

namespace Ends
variable (p : Ends S d e a b)
include p

theorem swap : Ends S a b d e := ⟨p.right,p.left,p.sep.symm⟩

theorem near : panel d ⊆ face b :=
  fun _ t => p.right.symm.out (p.left.left t) (disjoint_left.mp p.sep t)

theorem rim : seam d ⊆ belt e b :=
  subset_inter (p.left.trace.symm ▸ seam_sub e)
    ((seam_sub _).trans (p.near.trans (face_sub _)))

theorem outer : panel d ∩ belt e b = seam d :=
  Subset.antisymm (fun _ h => p.left.boundary.subset ⟨h.1,h.2.1⟩)
    (subset_inter (seam_sub d) p.rim)

theorem cover : panel e = panel a ∪ belt e b := by
  refine Subset.antisymm ?_ (union_subset (p.swap.near.trans (face_sub _)) inter_subset_left)
  intro z t
  exact (p.right.union.subset (p.left.right t)).imp id fun k => ⟨t,k⟩

theorem front : seam d ⊆ closure (between e b) := by
  intro z t
  have i : z ∈ closure (face e) := p.left.b.full.symm.subset (p.rim t).1
  have n : z ∉ panel a := disjoint_left.mp p.sep (seam_sub _ t)
  apply mem_closure_iff_nhds.mpr
  intro W w
  obtain ⟨v,⟨m,k⟩,l⟩ := mem_closure_iff_nhds.mp i _
    (inter_mem w (p.right.a.compact.isClosed.isOpen_compl.mem_nhds n))
  exact ⟨v,m,l,p.right.symm.out (p.left.right (face_sub _ l)) k⟩

theorem sides : belt e b = seam d ∪ seam a ∪ between e b := by
  have m : seam a ⊆ belt e b := by rw [belt,inter_comm]; exact p.swap.rim
  refine Subset.antisymm ?_ (union_subset (union_subset p.rim m)
    (inter_subset_inter (face_sub _) (face_sub _)))
  rintro z ⟨u,v⟩
  by_cases n : z ∈ seam d ∪ seam a
  · exact Or.inl n
  exact Or.inr ⟨p.left.symm.in_face u (fun t => n (Or.inl (p.left.trace.symm ▸ t))),
    p.right.symm.in_face v (fun t => n (Or.inr (p.right.trace.symm ▸ t)))⟩

theorem full : closure (between e b) = belt e b := by
  refine Subset.antisymm (closure_minimal (inter_subset_inter (face_sub _) (face_sub _))
    (p.left.b.compact.isClosed.inter p.right.b.compact.isClosed)) ?_
  rw [p.sides]
  exact union_subset (union_subset p.front (by rw [between,inter_comm]; exact p.swap.front)) subset_closure

theorem connected : IsPreconnected (between e b) := by
  obtain ⟨r,h,_,i⟩ := compact_core p.right.b p.left.a.compact.isClosed p.near
  let Z := b '' closedBall (0:Plane) r
  have t : closedBall (0:Plane) r ⊆ inner := fun z m =>
    inner_iff.mpr (by rw [mem_closedBall,dist_zero_right] at m; exact m.trans_lt h.2)
  have z : IsClosed Z := ((isCompact_closedBall _ _).image_of_continuousOn
    (p.right.b.cont.mono (t.trans inner_slab))).isClosed
  have span : b '' strip r ⊆ between e b := by
    intro x m
    have n := image_mono (f := b) (strip_inside r) m
    exact ⟨p.left.symm.out (p.right.right (face_sub _ n)) (disjoint_left.mp i m),n⟩
  have big : face b ∩ Zᶜ ⊆ b '' strip r := by
    rintro _ ⟨⟨y,m,rfl⟩,k⟩
    exact ⟨y,⟨lt_of_not_ge fun n => k ⟨y,by rwa [mem_closedBall,dist_zero_right],rfl⟩,
      inner_iff.mp m⟩,rfl⟩
  have con := (strip_connected h.1).image _ (p.right.b.cont.mono (strip_slab r))
  have miss : between e b ⊆ (panel a)ᶜ := fun _ l => disjoint_left.mp p.right.symm.miss l.2
  have step (U V : Set R3) (o : IsOpen U) (q : IsOpen V) (k : between e b ⊆ U ∪ V)
      (m : (between e b ∩ U).Nonempty) (n : (between e b ∩ V).Nonempty)
      (w : b '' strip r ⊆ U) : (between e b ∩ (U ∩ V)).Nonempty := by
    obtain ⟨x,j,l⟩ := m
    obtain ⟨y,f,g⟩ := n
    have a0 := p.right.a.compact.isClosed.isOpen_compl
    obtain ⟨v,d,s,h'⟩ := p.left.b.connected _ _ ((o.inter a0).union z.isOpen_compl)
      (q.inter a0) (by
        intro u v
        by_cases m : u ∈ panel a
        · exact Or.inl (Or.inr (fun e => disjoint_left.mp p.right.symm.miss
            (image_mono t e) m))
        have j : u ∈ between e b := ⟨v,p.right.symm.out (p.left.right (face_sub _ v)) m⟩
        exact (k j).imp (fun l => Or.inl ⟨l,m⟩) (fun l => ⟨l,m⟩))
      ⟨x,j.1,Or.inl ⟨l,miss j⟩⟩ ⟨y,f.1,g,miss f⟩
    have e0 := p.right.symm.out (p.left.right (face_sub _ d)) h'.2
    exact ⟨v,⟨d,e0⟩,s.elim And.left (fun b => w (big ⟨e0,b⟩)),h'.1⟩
  intro U V o q k m n
  by_cases j : (b '' strip r ∩ U).Nonempty
  · by_cases l : (b '' strip r ∩ V).Nonempty
    · obtain ⟨x,a,s⟩ := con _ _ o q (span.trans k) j l
      exact ⟨x,span a,s⟩
    exact step U V o q k m n (fun _ a => (k (span a)).resolve_right (fun b => l ⟨_,a,b⟩))
  rw [inter_comm U V]
  exact step V U q o (by rwa [union_comm]) n m
    (fun _ a => (k (span a)).resolve_left (fun b => j ⟨_,a,b⟩))

end Ends

end
end Tame.Cut

end
