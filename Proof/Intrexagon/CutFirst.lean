module

public import Intrexagon.CutPanels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T V D K L : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}

theorem matched_division (p : Round T) (q : Disk d) (s : seam d ⊆ T)
    (i : y ∈ T) (t : y ∉ seam d) :
    ∃ a b, Divide T a b ∧ EqOn d a Poly.edge ∧ seam a = seam d ∧ y ∈ face a := by
  obtain ⟨u,v,f,l,k⟩ := divide_off p q.loop s i t
  obtain ⟨a,w,j,r,g⟩ := f.symm.rechart q (l.symm.trans f.trace)
  obtain ⟨b,h,e⟩ := p.other r (w.subset.trans f.right)
  have z : Divide T a b := ⟨h,e⟩
  exact ⟨a,b,z,g,j,z.in_face (w.symm.subset (face_sub _ k)) (j.symm ▸ t)⟩

theorem seam_match (h : EqOn d a Poly.edge) : seam d = seam a :=
  congrArg range (funext fun _ => h (mem_range_self _))

theorem Rings_restrict (h : Rings K C) (k : ∀ L ∈ C, L ⊆ D ∨ Disjoint L D) :
    Rings (K ∩ D) {L ∈ C | L ⊆ D} := by
  refine ⟨h.finite.sep _,fun L m => h.loops L m.1,
    fun L m B n => h.sep _ m.1 _ n.1,?_⟩
  rw [h.union]
  apply Subset.antisymm
  · rintro x ⟨⟨L,m,t⟩,i⟩
    exact ⟨L,⟨m,(k L m).resolve_right (fun q => disjoint_left.mp q t i)⟩,t⟩
  rintro x ⟨L,⟨m,t⟩,i⟩
  exact ⟨⟨L,m,i⟩,t i⟩

theorem restrict_face (h : Rings K C) (m : K ⊆ S) (p : Divide S d e) (l : seam d ∈ C) :
    Rings (K ∩ face d) {L ∈ C | L ⊆ face d} := by
  apply Rings_restrict h
  intro L i
  by_cases t : L = seam d
  · exact Or.inr (t.symm ▸ p.a.exclude.symm)
  rcases p.only (loop_connected (h.loops _ i)) ((h.sub i).trans m) (h.sep _ i _ l t) with r|r
  · exact Or.inl r
  exact Or.inr (p.dis.symm.mono_left r)

theorem rings_closed (h : Rings K C) : IsClosed K := by
  rw [h.union]
  exact h.finite.isClosed_sUnion fun _ m => loop_closed (h.loops _ m)

theorem rings_smaller (h : Rings K C) (p : Divide S d e) (l : seam d ∈ C) :
    {L ∈ C | L ⊆ face d}.ncard < C.ncard := by
  refine Set.ncard_lt_ncard ⟨fun _ k => k.1,?_⟩ h.finite
  intro r
  obtain ⟨x,m⟩ := loop_nonempty (h.loops _ l)
  exact disjoint_left.mp p.a.exclude ((r l).2 m) m

theorem innermost (p : Round S) (h : Rings K C) (m : K ⊆ S)
    (a : x ∈ S) (b : x ∉ K) (k : K.Nonempty) :
    ∃ d e, Divide S d e ∧ seam d ∈ C ∧ x ∈ face e ∧ Disjoint (face d) K := by
  have div (i : C) : ∃ d e, Divide S d e ∧ seam d = i.val ∧ x ∈ face e :=
    divide_off p (h.loops _ i.property) ((h.sub i.property).trans m) a
      (fun j => b (h.sub i.property j))
  choose d e q w t using div
  let N (i : C) := {L ∈ C | L ⊆ face (d i)}
  obtain ⟨y,u⟩ := k
  rw [h.union] at u
  obtain ⟨V,v,_⟩ := u
  have := h.finite.fintype
  obtain ⟨i,_,r⟩ := Set.exists_min_image (univ : Set C) (fun i => (N i).ncard)
    finite_univ ⟨⟨V,v⟩,mem_univ _⟩
  have l : seam (d i) ∈ C := (w i).symm ▸ i.property
  refine ⟨d i,e i,q i,l,t i,disjoint_left.mpr ?_⟩
  intro z f g
  have j := restrict_face h m (q i) l
  obtain ⟨B,u,n⟩ := j.union.subset ⟨g,f⟩
  let o : C := ⟨B,u.1⟩
  have z0 : seam (d o) ⊆ face (d i) := (w o).subset.trans u.2
  have sub := (q i).smaller (q o) z0 (t i) (t o)
  have lt : N o ⊂ N i := by
    refine ⟨fun _ k => ⟨k.1,k.2.trans ((face_sub _).trans sub)⟩,fun v => ?_⟩
    have e : seam (d o) ∈ N i := ⟨(w o).symm ▸ o.property,z0⟩
    have m : z ∈ seam (d o) := (w o).symm.subset n
    exact disjoint_left.mp (q o).a.exclude ((v e).2 m) m
  exact (Set.ncard_lt_ncard lt (h.finite.sep _)).not_ge (r o (mem_univ _))

end
end Tame.Cut

end
