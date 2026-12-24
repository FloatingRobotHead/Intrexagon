module

public import Intrexagon.HalfGuards

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed Stack Turn Flow
noncomputable section

structure GuardMotions (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) : Prop where
  left : ∀ {L R ε f l}, OrderedSides J K p m L t R → Parted J K p L t R ε f →
    RegularLevels J K p (𝓝[<] t) → l ∈ Ioo L t → LeftGuard J K p m L l t → MoveLeft f L l t
  right : ∀ {L R ε f r}, OrderedSides J K p m L t R → Parted J K p L t R ε f →
    RegularLevels J K p (𝓝[>] t) → r ∈ Ioo t R → RightGuard J K p m t r R → MoveRight f t r R

variable {J : Camera} {K : Knot} {p L t R ε : ℝ} {m : Mode} {f : ℝ → Strip}

theorem GuardMotions.cut_left (g : GuardMotions J K p t m)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (s : OrderedSides J K p m L t R) (d : Parted J K p L t R ε f)
    (c : FlatRange J K p (Icc L t) ∨ (RegularLevels J K p (𝓝[<] t) ∧ LeftType J K p L t)) :
    LeftCut f L t := by
  rcases c with flat|⟨r,u⟩
  · exact s.flat_left v d flat
  suffices h : ∃ᶠ l in 𝓝[<] t, MoveLeft f L l t by
    intro δ pos
    obtain ⟨l,ml,w⟩ := frequently_iff.mp h (Ioo_mem_nhdsLT (max_lt s.lt (sub_lt_self _ pos)))
    exact ⟨l,ml,w δ pos⟩
  by_cases hit : PairsLeft (StraddleB J K p m) t
  · exact Filter.Frequently.mono (u.guards s.toTarget v dc no r s.noHigher hit.deep)
      fun _ q => g.left s d r q.1 q.2
  cases m with
  | plane =>
    exact (s.ordinary_left v r hit).mono fun _ q =>
      g.left s d r ⟨q.ab,q.bc⟩ (.ordinary rfl q)
  | straight =>
    exact (Filter.Frequently.and_eventually r (s.clear_left v hit)).mono fun _ q =>
      s.use_left v d (FreeCut.of_absence q.2.1.1 q.2.1.2 (fun _ m =>
        s.live _ (Icc_subset_Icc_right s.tr.le m)) q.1 q.2.2)

theorem GuardMotions.cut_right (g : GuardMotions J K p t m)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (s : OrderedSides J K p m L t R) (d : Parted J K p L t R ε f)
    (c : FlatRange J K p (Icc t R) ∨ (RegularLevels J K p (𝓝[>] t) ∧ RightType J K p t R)) :
    RightCut f t R := by
  rcases c with flat|⟨r,u⟩
  · exact s.flat_right v d flat
  suffices h : ∃ᶠ l in 𝓝[>] t, MoveRight f t l R by
    intro δ pos
    obtain ⟨l,ml,w⟩ := frequently_iff.mp h (Ioo_mem_nhdsGT (lt_min s.tr (lt_add_of_pos_right _ pos)))
    exact ⟨l,ml,w δ pos⟩
  by_cases hit : PairsRight (StraddleB J K p m) t
  · exact Filter.Frequently.mono (u.guards s v dc no r hit.deep)
      fun _ q => g.right s d r q.1 q.2
  cases m with
  | plane =>
    exact (s.ordinary_right v r hit).mono fun _ q =>
      g.right s d r ⟨q.ab,q.bc⟩ (.ordinary rfl q)
  | straight =>
    exact (Filter.Frequently.and_eventually r (s.clear_right v hit)).mono fun _ q =>
      s.use_right v d (FreeCut.of_absence q.2.1.1 q.2.1.2 (fun _ m =>
        s.live _ (Icc_subset_Icc_left s.lt.le m)) q.1 q.2.2)

theorem GuardMotions.halves (g : GuardMotions J K p t m)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (s : OrderedSides J K p m L t R) :
    ∃ a b, OrderedSides J K p m a t b ∧ Independent J K p a t b := by
  have left : ∃ l ∈ Ico L t, FlatRange J K p (Icc l t) ∨
      (RegularLevels J K p (𝓝[<] t) ∧ LeftType J K p l t) := by
    by_cases r : RegularLevels J K p (𝓝[<] t)
    · obtain ⟨l,m,h⟩ := select_left J K p s.lt
      exact ⟨l,m,.inr ⟨r,h⟩⟩
    obtain ⟨l,m,h⟩ := left_shrink s.lt (not_frequently.mp r)
    exact ⟨l,m,.inl (s.extreme_interval v (Icc_subset_Icc m.1 s.tr.le) ⟨m.2.le,le_rfl⟩
      isPreconnected_Icc fun i n ne => not_not.mp (h i ⟨n.1,n.2.lt_of_ne ne⟩))⟩
  have right : ∃ r ∈ Ioc t R, FlatRange J K p (Icc t r) ∨
      (RegularLevels J K p (𝓝[>] t) ∧ RightType J K p t r) := by
    by_cases x : RegularLevels J K p (𝓝[>] t)
    · obtain ⟨r,m,h⟩ := v.select_right s.tr
      exact ⟨r,m,.inr ⟨x,h⟩⟩
    obtain ⟨r,m,h⟩ := right_shrink s.tr (not_frequently.mp x)
    exact ⟨r,m,.inl (s.extreme_interval v (Icc_subset_Icc s.lt.le m.2) ⟨le_rfl,m.1.le⟩
      isPreconnected_Icc fun i n ne => not_not.mp (h i ⟨n.1.lt_of_ne ne.symm,n.2⟩))⟩
  obtain ⟨l,ml,hl⟩ := left
  obtain ⟨r,mr,hr⟩ := right
  have y := s.shrink ml mr
  exact ⟨_,_,y,fun _ _ d => ⟨g.cut_left v dc no y d hl,g.cut_right v dc no y d hr⟩⟩

theorem GuardMotions.box (g : GuardMotions J K p t m)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (sp : Split J K p) (d : Dust J K p m) (s : OrderedSides J K p m L t R) :
    View.BoxAt K t := by
  by_contra fail
  obtain ⟨a,b,y,f⟩ := g.halves v dc no s
  exact fail (y.prepared v (y.prepare_halves v fail sp d f))

end
end Tame.Level

end
