module

public import Intrexagon.GlideReturn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r s L R : ℝ} {D V : Set ℝ}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M N : Strip ≃ₜ Strip} {f : ℝ → Strip}

def RightRule (J : Camera) (K : Knot) (t p : ℝ) :=
  ∀ {L R : ℝ}, OrdArc J K p L t R → Above J K p t t R → FullRight J K t p →
    ∀ f, OpenHalves f L t R → LowerBy (Chord.image J K p) f (Icc t R) → RightCut f t R

theorem UpperArc.quiet (h : UpperArc J K p L t R) (u : ∀ i ∈ Icc L r, ¬ Force J K p t i)
    (rr : r ≤ R) : QuietAxis J K p L t r := by
  intro i mi j mj _ f e
  have k := Icc_subset_Icc (le_refl L) rr
  exact (h.active _ (k mi) _ (k mj) f e).elim (u _ mi) (u _ mj)

theorem left_neighborhood (x : ¬ FullLeft J K t p) :
    ∀ᶠ i in 𝓝 t, i ≤ t → ¬ Force J K p t i := by
  filter_upwards [eventually_nhdsWithin_iff.mp (not_frequently.mp x)] with i n l
  rcases l.eq_or_lt with rfl|k
  · exact fun f => lt_irrefl _ f.1.lt
  exact n k

theorem right_neighborhood (x : ¬ FullRight J K t p) :
    ∀ᶠ i in 𝓝 t, t ≤ i → ¬ Force J K p t i := by
  filter_upwards [eventually_nhdsWithin_iff.mp (not_frequently.mp x)] with i n l
  rcases l.eq_or_lt with rfl|k
  · exact fun f => lt_irrefl _ f.1.lt
  exact n k

theorem Scene.quiet_left (s : Scene J K t D C p) (up : Higher J K t p)
    (n : ¬ FullLeft J K t p) (miss : ¬ Across t (StraddleB J K p .plane))
    (rule : RightRule J K t p) : View.BoxAt K t := by
  have condition : ∀ᶠ i in 𝓝 t, ¬ FullRight J K t p → t ≤ i → ¬ Force J K p t i := by
    by_cases z : FullRight J K t p
    · exact Eventually.of_forall fun _ w => (w z).elim
    exact (right_neighborhood z).mono fun _ d _ => d
  obtain ⟨V,v,g⟩ := s.allows
  obtain ⟨a,k,b,w,y⟩ := missing_of_not_across miss
  obtain ⟨L,R,h,q⟩ := s.higher_arc up (inter_mem v (inter_mem (Ioo_mem_nhds k w)
    (inter_mem (left_neighborhood n) condition)))
  have absent (i) (m : i ∈ Icc L t) : ¬ Force J K p t i := (q (h.track.left m)).2.2.1 m.2
  have no : Missing (StraddleB J K p .plane) L t R := by
    intro i mi j mj
    exact y i ⟨(q (h.track.left (Ico_subset_Icc_self mi))).2.1.1,mi.2⟩
      j ⟨mj.1,(q (h.track.right (Ioc_subset_Icc_self mj))).2.1.2⟩
  have move := g h (fun _ m => (q m).1)
  obtain ⟨S,M,u,l,side⟩ : ∃ S M, PreparedView (Chord.image J K p) L t R S M ∧
      Icc L t ⊆ S ∧ ((FullRight J K t p ∧ S = Icc L t) ∨
        (Icc t R ⊆ S ∧ QuietAxis J K p L t R)) := by
    by_cases z : FullRight J K t p
    · obtain ⟨M,u⟩ := move (Icc L t) (Icc t R) isCompact_Icc isCompact_Icc
        (Icc_union_Icc_eq_Icc h.lt.le h.tr.le) (left_mem_Icc.mpr h.tr.le)
        (fun _ a b => a.2.antisymm b.1) absent
      exact ⟨_,M,u,Subset.rfl,.inl ⟨z,rfl⟩⟩
    have all (i) (m : i ∈ Icc L R) : ¬ Force J K p t i :=
      (le_total i t).elim (q m).2.2.1 ((q m).2.2.2 z)
    have mt : t ∈ Icc L R := ⟨h.lt.le,h.tr.le⟩
    obtain ⟨M,u⟩ := move (Icc L R) {t} isCompact_Icc isCompact_singleton
      (union_eq_self_of_subset_right (singleton_subset_iff.mpr mt)) rfl (fun _ _ e => e) all
    exact ⟨_,M,u,h.track.left,.inr ⟨h.track.right,h.quiet all le_rfl⟩⟩
  obtain ⟨N,m,o,lo,r⟩ := u.split h s.dust.sparse no l
  apply h.toOrdArc.box_of_cuts u.thin m lo r o
    (u.left h.toOrdArc s.dust (h.quiet absent h.tr.le) l o lo)
  rcases side with ⟨z,rfl⟩|⟨i,k⟩
  · have fixed : EqOn (M ∘ Chord.image J K p) (Chord.image J K p) (Icc t R) := by
      intro i mi
      rcases mi.1.eq_or_lt with d|d
      · subst i; exact u.center
      exact u.fixed i (h.track.right mi) (fun g => d.not_ge g.2)
    exact rule h.toOrdArc (fun i mi => h.above i (h.track.right mi)) z _ o (r.of_eq fixed)
  exact u.right h.toOrdArc s.dust k i o r

end
end Tame.Angle

end
