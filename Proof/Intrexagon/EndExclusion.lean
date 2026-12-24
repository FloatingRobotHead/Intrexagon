module

public import Intrexagon.QuietHalves

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

variable {J : Camera} {K : Knot} {p t L R a i j : ℝ} {m : Mode} {g : ℝ → ℝ}

theorem Active.flat_end (act : Active g i j) (flat : Flat g j) (z : g t = 0)
    (h : ∀ u ∈ Ico i j, Shares g t u) : t ∈ bothSet g := by
  rcases act with ⟨s,d⟩|⟨s,d⟩
  · obtain ⟨x,⟨ix,xj⟩,_⟩ := s.1
    have ij := ix.trans xj
    obtain ⟨u,⟨iu,uj⟩,pos⟩ := s.2 j ⟨ij,le_rfl⟩ s.1
    exact ⟨z,(h u ⟨iu.le,uj⟩).1 (fun e => e.self_of_nhds pos),
      (h i ⟨le_rfl,ij⟩).2 (d.resolve_left (flat_iff.mp flat).1)⟩
  obtain ⟨x,⟨ix,xj⟩,_⟩ := s.1
  have ij := ix.trans xj
  obtain ⟨u,⟨iu,uj⟩,pos⟩ := s.2 j ⟨ij,le_rfl⟩ s.1
  exact ⟨z,(h i ⟨le_rfl,ij⟩).1 ((minus_neg _ _).mp (d.resolve_left (flat_iff.mp flat.neg).1)),
    (h u ⟨iu.le,uj⟩).2 ((plus_neg _ _).mp (fun e => e.self_of_nhds pos))⟩

def NoHigher (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ico L t, ¬ Bond J K p t i

theorem OrderedSides.noHigher (s : OrderedSides J K p m L t R) : NoHigher J K p L t :=
  fun i mi h => (s.left i mi h.same.symm).not_gt h.lt

variable {u : ℝ}

theorem NoHigher.exclude (h : NoHigher J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (ut : u < t) :
    ∀ᶠ j in 𝓝 t, ∀ i ∈ Icc L u, ¬ Bond J K p j i := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro i mi
  have it := mi.2.trans_lt ut
  apply not_frequently.mp
  intro f
  have sw : Tendsto Prod.swap (𝓝 (t,i)) (𝓝 (i,t)) := continuous_swap.tendsto _
  exact h i ⟨mi.1,it⟩ (bond_limit v.faithful (r.live i ⟨mi.1,it.le.trans r.tr.le⟩)
    (on_front v.mark) it (r.small mi.1 r.tr.le) (sw.frequently f))

theorem NoHigher.exterior (h : NoHigher J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (ut : u < t) :
    ∃ b < t, ∀ j ∈ Ioc b t, ∀ i ∈ Icc L u, ¬ Bond J K p j i := by
  obtain ⟨b,w,⟨bt,tw⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.exclude r v ut)
  exact ⟨b,bt,fun _ m => sub ⟨m.1,m.2.trans_lt tw⟩⟩

theorem OrderedSides.near_right (s : OrderedSides J K p m L t R) (v : Chosen J K p t)
    (mj : j ∈ Ioc t R) : ∀ᶠ w : ℝ × ℝ in 𝓝 (t,j),
      w.1 ∈ Icc t R → w.2 ∈ Icc t R → ¬ StraddleB J K p m w.1 w.2 := by
  suffices h : ¬ ∃ᶠ w : ℝ × ℝ in 𝓝 (t,j),
      w.1 ∈ Icc t R ∧ w.2 ∈ Icc t R ∧ StraddleB J K p m w.1 w.2 from
    (not_frequently.mp h).mono fun _ n i k a => n ⟨i,k,a⟩
  intro h
  have o := bond_limit v.faithful (on_front v.mark)
    (s.live j ⟨s.lt.le.trans mj.1.le,mj.2⟩) mj.1 (s.small s.lt.le mj.2)
    (h.mono fun _ a => a.2.2.bond)
  obtain ⟨_,flat,miss⟩ := (s.right j mj o.same).resolve_left o.lt.not_gt
  have next : ∀ᶠ w : ℝ × ℝ in 𝓝 (t,j), Flat (signal J K p) w.2 :=
    (continuous_snd.tendsto (t,j)).eventually (Filter.Eventually.eventually_nhds flat)
  obtain ⟨w,⟨u,q,d⟩,fl⟩ := (h.and_eventually next).exists
  have z : ordinate J K p w.1 = 0 := by
    rw [← d.bond.on]
    apply d.bond.low.level_iff.mp
    rw [level_zero]
    unfold Flat at fl
    exact fl.self_of_nhds
  have act := d.act z (Or.inl rfl)
  rw [level_zero] at act
  exact miss (act.flat_end fl v.mark.level (fun _ e =>
    s.share _ ⟨s.lt.le.trans (u.1.trans e.1),e.2.le.trans q.2⟩))

theorem OrderedSides.exclude_right (s : OrderedSides J K p m L t R) (v : Chosen J K p t)
    (ta : t < a) :
    ∀ᶠ i in 𝓝 t, i ∈ Icc t R → ∀ j ∈ Icc a R, ¬ StraddleB J K p m i j := by
  have e : ∀ᶠ i in 𝓝 t, ∀ j ∈ Icc a R, i ∈ Icc t R → j ∈ Icc t R →
      ¬ StraddleB J K p m i j :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun j mj =>
      s.near_right v ⟨ta.trans_le mj.1,mj.2⟩
  exact e.mono fun _ h mi j mj => h _ mj mi ⟨ta.le.trans mj.1,mj.2⟩

end
end Tame.Level

end
