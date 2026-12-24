module

public import Intrexagon.RingOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D K L : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f g : R3 → ℝ}
  {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}

structure Gap (S T U V : Set R3) (d e a b : Plane → R3) : Prop where
  left : Divide S d e
  right : Divide S a b
  sep : Disjoint (panel d) (panel a)
  start : seam d ⊆ T ∩ U
  finish : seam a ⊆ T ∩ V
  clear : Disjoint (face e ∩ face b) T

theorem Gap.swap (h : Gap S T U V d e a b) : Gap S T V U a b d e :=
  ⟨h.right,h.left,h.sep.symm,h.finish,h.start,by rw [inter_comm]; exact h.clear⟩

theorem gap_away {ι : Type*} {l r : ι} {D E : ι → Plane → R3} {f : ι → ℕ}
    (w : Rings (S ∩ T) C)
    (h : ∀ i, Level S C x y (D i) (E i)) (le : f l ≤ f r)
    (i : ∀ j k, j ≠ k → seam (D j) ≠ seam (D k))
    (j : ∀ L ∈ C, ∃ k, seam (D k) = L)
    (k : ∀ a, f a = rankAt C (D a)) (n : l ≠ r)
    (p : ∀ a, a ≠ l → a ≠ r → (f a < f l ∧ f a < f r) ∨ (f l < f a ∧ f r < f a)) :
    Disjoint (panel (D l)) (panel (E r)) ∧ Disjoint (face (E l) ∩ face (D r)) T := by
  have ord {a b : ι} (v : a ≠ b) (t : f a ≤ f b) :=
    (h a).lt (h b) w (i a b v) (by rwa [← k,← k])
  refine ⟨(h r).split.miss.mono_left (ord n le).1,disjoint_left.mpr ?_⟩
  intro z m g
  obtain ⟨L,b,q⟩ := w.union.subset ⟨(h l).split.right (face_sub _ m.1),g⟩
  obtain ⟨a,rfl⟩ := j _ b
  have l0 : a ≠ l := by
    rintro rfl
    exact disjoint_left.mp (h a).split.symm.miss m.1 (seam_sub _ q)
  have r0 : a ≠ r := by
    rintro rfl
    exact disjoint_left.mp (h a).split.a.exclude m.2 q
  rcases p a l0 r0 with c|c
  · exact disjoint_left.mp (h l).split.dis ((ord l0 c.1.le).1 (seam_sub _ q)) m.1
  exact disjoint_left.mp (h a).split.a.exclude ((ord r0.symm c.2.le).1 (face_sub _ m.2)) q

theorem choose_gap (w : Rings (S ∩ T) C) (h : Essential S C x y)
    (s : Through K S x y) (z : Disjoint (S ∩ T) K) (m : ∀ L ∈ C, L ⊆ U ∨ L ⊆ V)
    (n : Disjoint U V) (p : (S ∩ T ∩ U).Nonempty) (q : (S ∩ T ∩ V).Nonempty) :
    ∃ d e a b, Gap S T U V d e a b ∧ seam d ∈ C ∧ seam a ∈ C := by
  have r (i : C) : ∃ d e, Level S C x y d e ∧ seam d = i.val := by
    obtain ⟨d,e,g,t,f⟩ := divide_off s.round (w.loops _ i.property)
      ((w.sub i.property).trans inter_subset_left) s.last.sheet
      (disjoint_right.mp (z.mono_left (w.sub i.property)) s.last.knot)
    have k : seam d ∈ C := t.symm ▸ i.property
    exact ⟨d,e,⟨g,k,h.sides s g k (z.mono_left (w.sub k)) f,f⟩,t⟩
  choose D E r j using r
  let f := fun i => rankAt C (D i)
  let X : Set C := {i | i.val ⊆ U}
  let Y : Set C := {i | i.val ⊆ V}
  have a0 : X.Nonempty := by
    obtain ⟨z,t,d⟩ := p
    obtain ⟨L,i,b⟩ := w.union.subset t
    exact ⟨⟨L,i⟩,(m _ i).resolve_right (fun g => disjoint_left.mp n d (g b))⟩
  have b0 : Y.Nonempty := by
    obtain ⟨z,t,d⟩ := q
    obtain ⟨L,i,b⟩ := w.union.subset t
    exact ⟨⟨L,i⟩,(m _ i).resolve_left (fun g => disjoint_left.mp n (g b) d)⟩
  have d0 : Disjoint X Y := by
    rw [disjoint_left]
    intro i b c
    obtain ⟨x,g⟩ := loop_nonempty (w.loops _ i.property)
    exact disjoint_left.mp n (b g) (c g)
  have inj (i k : C) (l : i ≠ k) : seam (D i) ≠ seam (D k) :=
    fun e => l (Subtype.ext ((j i).symm.trans (e.trans (j k))))
  have c0 : X ∪ Y = univ := eq_univ_of_forall fun i => m _ i.property
  have all (L) (i : L ∈ C) : ∃ k, seam (D k) = L := ⟨⟨L,i⟩,j _⟩
  obtain ⟨a,t,b,u,k⟩ := adjacent_values f X Y a0 b0 d0 c0
    (fun i k e => Classical.byContradiction (fun n => (r i).le (r k) w (inj i k n) e))
  have l : a ≠ b := fun i => disjoint_left.mp d0 (i ▸ t) u
  have left : seam (D a) ⊆ T ∩ U :=
    (j a).subset.trans (subset_inter ((w.sub a.property).trans inter_subset_right) t)
  have right : seam (D b) ⊆ T ∩ V :=
    (j b).subset.trans (subset_inter ((w.sub b.property).trans inter_subset_right) u)
  rcases le_total (f a) (f b) with le|le
  · obtain ⟨i,y⟩ := gap_away w r le inj all (fun _ => rfl) l k
    exact ⟨_,_,_,_,⟨(r a).split,(r b).split.symm,i,left,(r b).split.trace ▸ right,y⟩,(r a).loop,(r b).swap.loop⟩
  obtain ⟨i,y⟩ := gap_away w r le inj all (fun _ => rfl) l.symm
    (fun z w t => (k z t w).imp And.symm And.symm)
  exact ⟨_,_,_,_,Gap.swap ⟨(r b).split,(r a).split.symm,i,right,(r a).split.trace ▸ left,y⟩,(r a).swap.loop,(r b).loop⟩

end
end Tame.Cut

end
