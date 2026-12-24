module

public import Intrexagon.FreezeViewer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Filter Topology Set

theorem straddle_of_nhds {S : Set ℝ} {x : ℝ} (m : S ∈ 𝓝 x) :
    (∃ a < x, a ∈ S) ∧ ∃ b > x, b ∈ S := by
  obtain ⟨a,b,e,h,o⟩ := exists_Icc_mem_subset_of_mem_nhds m
  obtain ⟨l,r⟩ := Icc_mem_nhds_iff.mp h
  exact ⟨⟨a,l,o (left_mem_Icc.mpr (e.1.trans e.2))⟩,b,r,o (right_mem_Icc.mpr (e.1.trans e.2))⟩

theorem interval_cover {L R b : ℝ} {g : ℝ → ℝ} (cg : ContinuousOn g (Icc L R))
    (inj : InjOn g (Icc L R)) (m : b ∈ Ioo L R) : g '' Icc L R ∈ 𝓝 (g b) := by
  have x := m.1.trans m.2
  have l := left_mem_Icc.mpr x.le
  have r := right_mem_Icc.mpr x.le
  have k := Ioo_subset_Icc_self m
  rcases le_total (g L) (g R) with u|u
  · have s := cg.strictMonoOn_of_injOn_Icc x.le u inj
    exact mem_of_superset (Icc_mem_nhds (s l k m.1) (s k r m.2)) (intermediate_value_Icc x.le cg)
  have s := cg.strictAntiOn_of_injOn_Icc x.le u inj
  exact mem_of_superset (Icc_mem_nhds (s k r m.2) (s l k m.1)) (intermediate_value_Icc' x.le cg)

end Tame.Level

namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

structure Lateral (J : Camera) (K : Knot) (p : ℝ) : Prop where
  side : ∀ᶠ q in 𝓝 p, J.L (ray K p q) = 0
  flat : Flat (signal J K p) p
  turns : Minus (fun q => J.X (ray K p q)) p ∧ Plus (fun q => J.X (ray K p q)) p

variable {J : Camera} {K : Knot} {p t a b : ℝ}

theorem two_sides {g : ℝ → ℝ} (c : Continuous g) (z : g p = 0)
    (near : ∃ W ∈ 𝓝 p, InjOn g W) : Minus g p ∧ Plus g p := by
  obtain ⟨W,hw,inj⟩ := near
  have both : ∀ U ∈ 𝓝 p, (∃ q ∈ U, g q < 0) ∧ ∃ q ∈ U, 0 < g q := by
    intro U hu
    obtain ⟨a,b,_,m,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hu hw)
    have t := interval_cover c.continuousOn (inj.mono (sub.trans inter_subset_right))
      (Icc_mem_nhds_iff.mp m)
    rw [z] at t
    obtain ⟨⟨_,l,x,mx,rfl⟩,_,r,y,my,rfl⟩ := straddle_of_nhds t
    exact ⟨⟨x,(sub mx).1,l⟩,y,(sub my).1,r⟩
  exact ⟨frequently_iff.mpr fun h => (both _ h).1,frequently_iff.mpr fun h => (both _ h).2⟩

theorem lateral (h : Chosen J K p t)
    (s : ∀ᶠ q in 𝓝 p, J.L (ray K p q) = 0) : Lateral J K p := by
  refine ⟨s,h.flat,two_sides (J.X.continuous.comp
    (show Continuous (ray K p) from K.continuous.sub continuous_const))
    (by simp [ray]) ?_⟩
  have win : p ∈ Ioo t (t+1) := ⟨h.tp,h.pt⟩
  refine ⟨_,inter_mem (isOpen_Ioo.mem_nhds win) (inter_mem s h.flat),?_⟩
  rintro i ⟨mi,li,yi⟩ j ⟨mj,lj,yj⟩ eq
  apply View.self_inj K t mi mj
  have e := h.faithful (ray K p i - ray K p j)
    (by rw [map_sub,li,lj,sub_self]) (by rw [map_sub,sub_eq_zero]; exact eq)
    (by rw [map_sub,sub_eq_zero]; exact Eq.trans yi (Eq.symm yj))
  simpa [ray] using sub_eq_zero.mp e

theorem Lateral.scope (h : Lateral J K p) : Scope J K p := by
  refine ⟨h.flat,?_⟩
  intro i j x y z m n ne P retain k
  have nz := separated_depth m n ne
  have split : Minus (equation J K p j x k i) p ∧ Plus (equation J K p j x k i) p := by
    have ev : ∀ᶠ q in 𝓝 p, equation J K p j x k i q =
        J.X (ray K p q) * (J.L (ray K p i) - J.L (ray K p j)) := by
      filter_upwards [h.side] with q eq
      simp [at_mark m,signed,eq]
    obtain ⟨s,r⟩ := h.turns
    rcases nz.lt_or_gt with l|g
    · exact ⟨(r.and_eventually ev).mono fun q a => by rw [a.2]; exact mul_neg_of_pos_of_neg a.1 l,
        (s.and_eventually ev).mono fun q a => by rw [a.2]; exact mul_pos_of_neg_of_neg a.1 l⟩
    exact ⟨(s.and_eventually ev).mono fun q a => by rw [a.2]; exact mul_neg_of_neg_of_pos a.1 g,
      (r.and_eventually ev).mono fun q a => by rw [a.2]; exact mul_pos a.1 g⟩
  obtain ⟨f,g⟩ := continuous_equation J K p j x k
  exact solve_near f g (retain i ⟨m.level,id,id⟩) (split.1.mono fun _ l => l.ne) (Or.inl split)

end
end Tame.Chord

end
