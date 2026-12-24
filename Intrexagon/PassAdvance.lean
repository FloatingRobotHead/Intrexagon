module

public import Intrexagon.PassFixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S T D W : Set Space} {a b u v t l r : ℝ}

theorem BoxAt.between (p : BoxAt K t) (i : l < t) (j : t < r) (k : r < l+1)
    (o : IsOpen W) (m : K.curve t ∈ W) (f : (K.curve '' Icc l r \ D).Finite) :
    ∃ (G : Space ≃ₜ R3) (a b : ℝ), PL.Made G ∧ Shell K G a b ∧
      l < a ∧ a < t ∧ t < b ∧ b < r ∧ cube G ⊆ W ∧ marks K a b ⊆ D := by
  let E := (K.curve '' Icc l r \ D) \ {K.curve t}
  let F := insert (K.curve l) (insert (K.curve r) E)
  have c : IsClosed F := ((f.sdiff.insert _).insert _).isClosed
  have n : K.curve t ∉ F := by
    rintro (e|e|e)
    · exact Ray.knot_distinct K i (j.trans k) e.symm
    · exact Ray.knot_distinct K j (k.trans (add_lt_add_left i 1)) e
    exact e.2 rfl
  obtain ⟨ε,z,d⟩ := Metric.isOpen_iff.mp (o.sdiff c) (K.curve t) ⟨m,n⟩
  obtain ⟨G,a,b,g,x,y,h,near,s⟩ := p ε z
  have sub : cube G ⊆ W \ F := fun w e => d (near w e)
  have hit {u} (e : u ∈ Icc a b) : K.curve u ∉ F :=
    (sub ((s u ⟨e.1,e.2.trans_lt h⟩).2.mpr e.2)).2
  have A : l < a := lt_of_not_ge (fun q => hit ⟨q,(i.trans y).le⟩ (Or.inl rfl))
  have B : b < r := lt_of_not_ge (fun q => hit ⟨(x.trans j).le,q⟩ (Or.inr (Or.inl rfl)))
  have mark {w : ℝ} (e : w ∈ Icc a b) (ne : K.curve w ≠ K.curve t) : K.curve w ∈ D := by
    by_contra q
    exact hit e (Or.inr (Or.inr ⟨⟨⟨w,⟨A.le.trans e.1,e.2.trans B.le⟩,rfl⟩,q⟩,ne⟩))
  refine ⟨G,a,b,g,⟨x.trans y,h,s⟩,A,x,y,B,sub.trans sdiff_subset,?_⟩
  rintro w (rfl|e)
  · exact mark ⟨le_rfl,(x.trans y).le⟩ (Ray.knot_distinct K x (y.trans h))
  rw [mem_singleton_iff.mp e]
  exact mark ⟨(x.trans y).le,le_rfl⟩ (Ray.knot_distinct K y (h.trans (add_lt_add_left x 1))).symm

theorem Links.advance (p : Links K H S a b) (q : Shell K G u v)
    (i : a < u) (j : u < b) (k : b < v) (l : v < a+1)
    (g : PL.Made G) (h : PL.Made H) (o : IsOpen W) (s : S ⊆ W)
    (d : cube G ⊆ W) (op : IsOpen D) (e : marks K u v ⊆ D) :
    ∃ (J : Space ≃ₜ R3) (B : Set Space), PL.Made J ∧ EqOn J H Dᶜ ∧ B ⊆ W ∧ Links K J B a v := by
  have n : marks K u v ⊆ D \ S := by
    intro z m
    refine ⟨e m,?_⟩
    rcases m with rfl|eq
    · exact Links.avoid p i (j.trans (k.trans l)) j.ne (i.trans j) (k.trans l)
    rw [mem_singleton_iff.mp eq]
    exact Links.avoid p ((i.trans j).trans k) l k.ne' (i.trans j) (k.trans l)
  obtain ⟨F,T,f,eq,b0,t⟩ := q.add g h o d (op.sdiff (Links.compact p).isClosed) n
  have a0 : EqOn F H S := fun _ z => eq (fun y => y.2 z)
  obtain ⟨B,b1,w⟩ := Links.merge (Links.agree p a0) t i j k l o s b0
  exact ⟨F,B,f,fun _ z => eq (fun y => z y.1),b1,w⟩

end
end Tame.View

end
