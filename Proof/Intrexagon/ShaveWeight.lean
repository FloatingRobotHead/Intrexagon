module

public import Intrexagon.TubeReads

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S U V D : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}

theorem Weight.join (p : Weight S U f) (q : Weight S V g) :
    Weight S (U ∪ V) (fun x => min (f x) (g x)) := by
  refine ⟨by have a := p.cont; have b := q.cont; fun_prop,p.pl.mn q.pl,fun x m => le_min (p.nn x m) (q.nn x m),?_⟩
  intro x m
  rw [mem_union,← p.zero x m,← q.zero x m]
  simp only [le_antisymm_iff,min_le_iff,le_min_iff,p.nn x m,q.nn x m,and_true]

theorem face_weight (q : Disk e) (j : panel e ⊆ S) (closed : IsClosed (S \ face e)) :
    ∃ g, Weight S (S \ face e) g := by
  classical
  let h := invFunOn e slab
  have a : Fit e slab (panel e) := Fit.inclusion q.cont q.inj
  have c : ContinuousOn h (panel e) := (a.inverse slab_compact).cont
  have l : Form (panel e) h := inverse_map q.inverse (fun _ m => a.left m)
  let g (x) := if x ∈ panel e then 1-‖h x‖ else 0
  have m : EqOn g (fun x => 1-‖h x‖) (panel e) := fun _ n => ite_eq_left n
  have v : EqOn g (fun _ => 0) (S \ face e) := by
    intro x i
    by_cases t : x ∈ panel e
    · obtain ⟨u,rfl⟩ := ((Disk.split e).subset t).resolve_left i.2
      rw [m t]
      change 1 - ‖h (e (rim u))‖ = 0
      rw [show h (e (rim u)) = rim u from a.left (rim_norm _).le,rim_norm,sub_self]
    exact ite_eq_right t
  have k := union_sdiff_cancel' (face_sub e) j
  have u : ContinuousOn g (panel e) := (continuousOn_const.sub c.norm).congr m
  have z : ContinuousOn g (S \ face e) := continuousOn_const.congr v
  refine ⟨g,⟨?_,?_,?_,?_⟩⟩
  · exact k ▸ u.union_of_isClosed z q.compact.isClosed closed
  · exact k ▸ (((Writes.const _ id 1).sub l.norm2).congr m.symm).join
      ((Writes.const _ id 0).congr v.symm)
  · intro x i
    by_cases n : x ∈ panel e
    · rw [m n]
      exact sub_nonneg.mpr ((a.inverse slab_compact).maps n)
    rw [v ⟨i,fun t => n (face_sub e t)⟩]
  intro x i
  refine ⟨fun t => ⟨i,?_⟩,fun n => v n⟩
  rintro ⟨y,b,rfl⟩
  simp only [m (a.maps (inner_slab b)),show h (e y) = y from a.left (inner_slab b)] at t
  exact (sub_pos.mpr (inner_iff.mp b)).ne' t

theorem weight (p : Round S) (q : Disk d) (s : panel d ⊆ S) :
    ∃ f, Weight S (panel d) f := by
  obtain ⟨e,h,z⟩ := p.other q s
  have t : Divide S d e := ⟨h,z⟩
  have eq : S \ face e = panel d :=
    Subset.antisymm (fun _ u => by_contra fun n => u.2 (t.symm.out u.1 n))
      (fun _ u => ⟨s u,disjoint_right.mp t.symm.miss u⟩)
  rw [← eq]
  exact face_weight h.b t.right (by rw [eq]; exact q.compact.isClosed)

end
end Tame.Cut

end
