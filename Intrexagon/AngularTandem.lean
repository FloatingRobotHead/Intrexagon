module

public import Intrexagon.AngularFirst

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j k x u v r s L R : ℝ} {D : Set ℝ} {B : Pt}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}

theorem Scene.short_same (s : Scene J K t D C p) (h : UpperArc J K p L t R)
    (g : Short J K p .plane L a l t t r R)
    (ll : L < l) (rr : r < R) (eq : proj J K p l = proj J K p r) :
    Movable J K p L l r R := by
  have u := g.b.bond.same.symm
  have v := eq.symm.trans u
  have nl := h.off l ⟨ll.le,g.lt.le.trans h.tr.le⟩
  have nr := h.off r ⟨h.lt.le.trans g.tr.le,rr.le⟩
  have left := h.protect_left h.core ll.le g.lt le_rfl h.tr.le g.b nl
  have right := h.protect_right h.core g.start g.al (g.lt.trans g.tr) rr.le g.f nr
  have br : Bond J K p t r :=
    ⟨g.b.bond.low,g.f.bond.high,v.symm,h.above _ ⟨h.lt.le.trans g.tr.le,rr.le⟩ g.tr.ne' v⟩
  apply s.middle h.toOrdArc ll g.lt g.tr rr u v h.above (h.short_weak g)
  intro x mx i mi b
  rcases mx with e|e
  · subst x
    have it : i < t := by
      rcases lt_trichotomy i t with k|k|k
      · exact k
      · subst i; exact (b.1.lt.not_gt g.b.bond.lt).elim
      exact (g.noF _ (right_mem_Icc.mpr ll.le) _ ⟨k,mi.2⟩
        (b.forward (h.off i ⟨(ll.trans mi.1).le,(mi.2.trans rr).le⟩))).elim
    exact s.protect g.b.bond b.1 ⟨mi.1,it⟩ left (Or.inr (Ico_mem_nhdsLT ll))
  rw [mem_singleton_iff] at e
  subst x
  exact s.protect br b.1 mi right (Or.inl (Ioc_mem_nhdsGT rr))

theorem Scene.pinned (s : Scene J K t D C p) (h : UpperArc J K p L t R)
    (ml : l ∈ Ioo L t) (mr : r ∈ Ioo t R)
    (b : Force J K p t l) (f : Force J K p t r)
    (noB : Missing (StraddleB J K p .plane) L t R)
    (noF : Missing (StraddleF J K p .plane) L t R) :
    Movable J K p L l r R := by
  have nl := h.off l ⟨ml.1.le,ml.2.le.trans h.tr.le⟩
  have nr := h.off r ⟨h.lt.le.trans mr.1.le,mr.2.le⟩
  have left := h.protect_left h.core ml.1.le ml.2 le_rfl h.tr.le (b.B nl) nl
  have right := h.protect_right h.core h.lt.le le_rfl mr.1 mr.2.le (f.forward nr) nr
  have nz (i) (m : i ∈ Ioo l r) := h.off i ⟨(ml.1.trans m.1).le,(m.2.trans mr.2).le⟩
  have lower (i) (mi : i ∈ Icc L R) (ne : i ≠ t) (j) (mj : j ∈ Ioo l r)
      (v : Force J K p i j) : j ≠ t := by
    rintro rfl
    exact h.no_lower mi ne v.1
  apply s.middle h.toOrdArc ml.1 ml.2 mr.1 mr.2 b.1.same.symm f.1.same.symm h.above
  · intro j mj
    constructor
    · intro i mi _ a g
      have it := mi.2.trans ml.2
      rcases (lower _ ⟨mi.1,it.le.trans h.tr.le⟩ it.ne _ mj ⟨a,g⟩).lt_or_gt with k|k
      · exact h.core.guard h.toTarget mi.1 mi.2 mj.1 k h.tr.le a b.1 (nz _ mj) g b.2
      exact noF _ ⟨mi.1,it⟩ _ ⟨k,(mj.2.trans mr.2).le⟩
        ((show Force J K p i j from ⟨a,g⟩).forward (nz _ mj))
    intro i mi _ a g
    have ti := mr.1.trans mi.1
    rcases (lower _ ⟨h.lt.le.trans ti.le,mi.2⟩ ti.ne' _ mj ⟨a,g⟩).lt_or_gt with k|k
    · exact noB _ ⟨(ml.1.trans mj.1).le,k⟩ _ ⟨ti,mi.2⟩
        ((show Force J K p i j from ⟨a,g⟩).B (nz _ mj))
    exact h.core.guard h.toTarget h.lt.le k mj.2 mi.1 mi.2 f.1 a nr f.2 g
  intro e me i m v
  rcases me with q|q
  · subst e
    rcases (lower _ ⟨ml.1.le,ml.2.le.trans h.tr.le⟩ ml.2.ne _ m v).lt_or_gt with k|k
    · exact s.protect b.1 v.1 ⟨m.1,k⟩ left (Or.inr (Ico_mem_nhdsLT ml.1))
    exact (noF _ ⟨ml.1.le,ml.2⟩ _ ⟨k,(m.2.trans mr.2).le⟩ (v.forward (nz _ m))).elim
  rw [mem_singleton_iff] at q
  subst e
  rcases (lower _ ⟨h.lt.le.trans mr.1.le,mr.2.le⟩ mr.1.ne' _ m v).lt_or_gt with k|k
  · exact (noB _ ⟨(ml.1.trans m.1).le,k⟩ _ ⟨mr.1,mr.2.le⟩ (v.B (nz _ m))).elim
  exact s.protect f.1 v.1 ⟨k,m.2⟩ right (Or.inl (Ioc_mem_nhdsGT mr.2))

end
end Tame.Angle

end
