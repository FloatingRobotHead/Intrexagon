module

public import Intrexagon.ShaveTent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S U D L : Set R3} {x y : R3} {E F : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}

theorem Weight.raise_at (w : Weight S D g) (ds : D ⊆ S) (p : LevelAt S f x) (t : U ∈ 𝓝 x) :
    ∃ G, Raise U f G ∧ EqOn G id D ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ∉ D → 0 < f (G y) := by
  obtain ⟨E,h,e,l,k⟩ := p
  have j : Tendsto E.symm (𝓝 0) (𝓝 x) := by
    rw [← e]; simpa using E.symm.continuous.tendsto (E x)
  obtain ⟨r,u,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (j (inter_mem t (inter_mem l k)))
  let project (y : R3) : R3 := (0,y.2)
  have a : Continuous project := continuous_const.prodMk continuous_snd
  let v := E.symm ∘ project
  have c : Continuous v := E.symm.continuous.comp a
  have g₀ : Form (closedBall 0 r) v := by
    have t : Form (project '' closedBall 0 r) E.symm :=
      h.2 _ ((isCompact_closedBall _ _).image a)
    exact Form.comp (y := project) t
      ((Writes.const _ id _).prod (Writes.ident _ id).snd) (mapsTo_image _ _)
  have sub : MapsTo v (closedBall 0 r) S := by
    intro y n
    have i : project y ∈ closedBall 0 r := by
      simp only [mem_closedBall,dist_zero_right,show ‖y‖ = max ‖y.1‖ ‖y.2‖ from Prod.norm_def _,max_le_iff] at n
      simp only [mem_closedBall,dist_zero_right,project,Prod.norm_mk,norm_zero,max_le_iff]
      exact ⟨u.le,n.2⟩
    exact (b i).2.1.mpr (by simp [project])
  have z : Form (closedBall 0 r) (g ∘ v) := Form.comp (y := v) w.pl g₀ sub
  obtain ⟨F,q,r₀,r₁,r₂⟩ := capped_tent u (w.cont.comp c.continuousOn sub) z
    (fun y z i => congrArg (g ∘ E.symm) (Prod.ext (rfl : (0:ℝ) = 0) i))
  let G := (E.trans F).trans E.symm
  have eq (y) : E (G y) = F (E y) := E.apply_symm_apply _
  have fixed (y) (d : ¬ (E y ∈ ball 0 r ∧ 0 < g (v (E y)))) : G y = y := by
    apply E.injective
    rw [eq]
    exact Prod.ext (le_antisymm (not_lt.mp (mt (r₂ _).mp d)) (r₁ _)) (r₀ _)
  have sign (y) (d : E y ∈ ball 0 r) :
      y ∈ U ∧ (y ∈ S ↔ (E y).1 = 0) ∧ f y = Sides.dir (E y).1 := by
    have a := b (ball_subset_closedBall d)
    simpa only [mem_preimage,mem_inter_iff,mem_ofPred_eq,E.symm_apply_apply] using a
  have go (y) (d : E y ∈ ball 0 r) : E (G y) ∈ ball 0 r := by
    by_contra o
    exact o ((G.injective (fixed (G y) (fun a => o a.1))).symm ▸ d)
  have up (y) (d : E y ∈ ball 0 r) (l : 0 < g (v (E y))) (i : f y = 0) : 0 < f (G y) := by
    have n : (E y).1 = 0 := by_contra fun n => (dir_ne.mpr n) ((sign y d).2.2.symm.trans i)
    rw [(sign _ (go y d)).2.2,eq,dir_pos (n.symm.trans_lt ((r₂ _).mpr ⟨d,l⟩))]
    exact one_pos
  have vt (y) (d : E y ∈ ball 0 r) (i : y ∈ S) : v (E y) = y :=
    E.symm_apply_eq.mpr (Prod.ext ((sign y d).2.1.mp i).symm rfl)
  refine ⟨G,⟨(h.trans q).trans h.symm,fun y n => fixed _ (fun d => n (sign y d.1).1),?_,?_⟩,?_,?_⟩
  · intro y
    by_cases n : E y ∈ ball 0 r
    · rw [(sign _ n).2.2,(sign _ (go y n)).2.2,eq]
      exact Coat.dir_le (r₁ _)
    rw [fixed _ (fun d => n d.1)]
  · intro y i j
    exact fixed _ (fun d => (up _ d.1 d.2 i).ne' j)
  · intro y n
    refine fixed _ ?_
    rintro ⟨d,i⟩
    have hy : y ∈ S := ds n
    rw [vt _ d hy,(w.zero y hy).mpr n] at i
    exact lt_irrefl _ i
  filter_upwards [(E.continuous.tendsto _).eventually (show ball (0:R3) r ∈ 𝓝 (E x) by rw [e]; exact ball_mem_nhds 0 u)] with y d i n
  apply up y d _ (by rw [(sign y d).2.2,(sign y d).2.1.mp i,dir_zero])
  rw [vt y d i]
  exact lt_of_le_of_ne (w.nn y i) (Ne.symm (mt (w.zero y i).mp n))

theorem Weight.raise_region (w : Weight S D g) (ds : D ⊆ S) (p : ∀ x ∈ L, LevelAt S f x) (k : IsCompact L) (m : L ⊆ S) (o : IsOpen U) (t : L ⊆ U) :
    ∃ G, Raise U f G ∧ EqOn G id D ∧ ∀ x ∈ L, x ∉ D → 0 < f (G x) := by
  suffices h : ∃ G, Raise U f G ∧ EqOn G id D ∧ ∀ x ∈ L, x ∉ D → 0 < f (G x) ∧ f x = 0 by
    obtain ⟨G,a,b,c⟩ := h
    exact ⟨G,a,b,fun x i j => (c x i j).1⟩
  apply k.induction_on (p := fun A => ∃ G, Raise U f G ∧ EqOn G id D ∧
    ∀ x ∈ A, x ∉ D → 0 < f (G x) ∧ f x = 0)
  · exact ⟨Homeomorph.refl _,⟨PL.linear (ContinuousLinearEquiv.refl ℝ _),
      fun _ _ => rfl,fun _ => le_rfl,fun _ _ _ => rfl⟩,fun _ _ => rfl,by simp⟩
  · rintro _ _ h ⟨G,a,b,c⟩
    exact ⟨_,a,b,fun x u => c x (h u)⟩
  · rintro _ _ ⟨G,a,b,c⟩ ⟨H,d,e,j⟩
    refine ⟨_,a.trans d,fun x u => (congrArg H (b u)).trans (e u),?_⟩
    rintro x (l|l) n
    · exact ⟨(c _ l n).1.trans_le (d.grows _),(c _ l n).2⟩
    obtain ⟨pos,m⟩ := j x l n
    refine ⟨?_,m⟩
    have v := m
    rcases (v.symm.trans_le (a.grows x)).eq_or_lt with r|r
    · rw [Homeomorph.trans_apply,a.zero x v r.symm]
      exact pos
    exact r.trans_le (d.grows _)
  intro x i
  obtain ⟨G,a,b,c⟩ := w.raise_at ds (p _ i) (o.mem_nhds (t i))
  exact ⟨_,inter_mem (mem_nhdsWithin_of_mem_nhds c) self_mem_nhdsWithin,G,a,b,
    fun _ u n => ⟨u.1 (m u.2) n,(p _ u.2).zero⟩⟩

theorem Weight.raise_set (w : Weight S D g) (ds : D ⊆ S) (p : Round S)
    (s : ∀ x, Signed S f x) (k : IsCompact L) (m : L ⊆ S) (o : IsOpen U) (t : L ⊆ U) :
    ∃ G, Raise U f G ∧ EqOn G id D ∧ ∀ x ∈ L, x ∉ D → 0 < f (G x) :=
  w.raise_region ds (fun _ i => p.level_at s (m i)) k m o t

end
end Tame.Cut

end
