module

public import Intrexagon.Clearance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {A b C e p t δ i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
variable {x y z a d l r : ℝ}
variable {g : ℝ → Strip} {u : Z} {X T E U : Set Z} {w ρ : ℝ}

def belowTimes (g : ℝ → Strip) (Q : Set ℝ) (b z : ℝ) :=
  {j ∈ insert b Q | (g j).1 ≤ z}

def belowTrace (g : ℝ → Strip) (Q : Set ℝ) (b z : ℝ) :=
  Tip.shadow g (belowTimes g Q b z)

theorem below_in (h : HalfFrame g A b C t P Q F) :
    belowTimes g Q b z ⊆ Icc A C :=
  fun _ v => insert_subset (Ioo_subset_Icc_self h.cut) h.tk.last v.1

theorem below_compact (h : HalfFrame g A b C t P Q F) (z : ℝ) :
    IsCompact (belowTimes g Q b z) := by
  obtain ⟨_,_,_,e,_⟩ := (Tip.intervals h).2
  have k : IsCompact (insert b Q) := by rw [e]; exact isCompact_Icc
  have sub := insert_subset (Ioo_subset_Icc_self h.cut) h.tk.last
  exact k.of_isClosed_subset ((h.tk.cont.fst.mono sub).preimage_isClosed_of_isClosed
    k.isClosed (isClosed_Iic (a := z))) (fun _ m => m.1)

theorem below_last (m : j ∈ belowTimes g Q b z) (l : z < (g b).1) : j ∈ Q :=
  m.1.resolve_left fun e => l.not_ge (e ▸ m.2)

theorem local_clearance (q : ∀ᶠ v in 𝓝 u, v ∈ E → v ∈ U)
    (g : ∀ r > 0, ∃ G, Clearance u X U T r G ∧ G u ∉ T)
    (p : 0 < δ) :
    ∃ G, Clearance u X E T δ G ∧ G u ∉ T := by
  obtain ⟨ρ,y,a⟩ := Metric.mem_nhds_iff.mp q
  obtain ⟨r,d,z⟩ := exists_between (lt_min p y)
  have l := (lt_min_iff.mp z).2
  obtain ⟨G,h,b⟩ := g r d
  refine ⟨G,⟨h.approx,fun x m => h.support x (le_trans (lt_min_iff.mp z).1.le m),
    fun m => h.cut (a ((h.support.stays ((dist_self _).trans_lt d)).trans l) m),?_⟩,b⟩
  intro x m n
  by_cases k : G x ∈ ball u ρ
  · exact h.stays _ m (a k n)
  have e := G.injective (h.support _ (l.le.trans (not_lt.mp k)))
  refine ⟨e,fun _ => ?_⟩
  rw [e] at k
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds (l.trans_le (not_lt.mp k)))] with v y using h.support v (le_of_lt y)

theorem straight_trace {D : Set ℝ} (ac : A < C) (c : ContinuousOn g (Icc A C))
    (thin : Thin g (Icc A C) (g b).2)
    (k : IsCompact D) (inc : D ⊆ Icc A C)
    (sx : Tip.SoleTip X (g b).2) (mx : (g b).2 ∈ X)
    (near : ∀ i ∈ D, ∀ᶠ j in 𝓝[Icc A C] i, (g j).2 ∈ X → (g j).2 = (g b).2)
    (T : Set Z) (pos : 0 < δ) :
    ∃ G, Clearance (g b).2 X (Tip.shadow g D) T δ G := by
  let B := visits g D (g b).2
  have cp : IsCompact B := visits_compact k (c.mono inc) _
  by_cases n : B.Nonempty
  · obtain ⟨W,bw⟩ := enlarge ac c thin cp n
      (fun _ m => ⟨inc m.1,m.2⟩) (fun i m => near i m.1)
    have hit : (g b).2 ∈ Tip.shadow g W := by
      obtain ⟨j,t⟩ := n
      exact ⟨j,mem_of_mem_nhdsWithin (inc t.1) (bw.thick _ t),t.2⟩
    refine clear_straight sx mx ?_ (bw.compact.image_of_continuousOn (c.snd.mono bw.sub))
      bw.conn bw.other hit ?_ ?_ T pos
    · rintro _ ⟨v,j,a,rfl⟩
      exact (near j a).self_of_nhdsWithin (inc a) v
    · rintro _ ⟨⟨j,a,rfl⟩,v⟩
      exact bw.keep j a v
    obtain ⟨ρ,p,y⟩ := Tip.localize k (c.snd.mono inc) (p := fun j => j ∈ W)
      (fun _ m z => nhdsWithin_mono _ inc (bw.thick _ ⟨m,z⟩))
    filter_upwards [ball_mem_nhds (g b).2 p] with v h w
    obtain ⟨j,f,rfl⟩ := w
    exact ⟨j,y j f h,rfl⟩
  refine ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Z)).made,
    fun _ _ => rfl,?_,fun _ _ _ => ⟨rfl,fun _ => Eventually.of_forall fun _ => rfl⟩⟩
  rintro ⟨j,m,e⟩
  exact n ⟨j,m,e⟩

theorem MarkedRanks.straight_lower {D : Set ℝ} (h : MarkedRanks g A b C P Q)
    (ac : A < C) (thin : Thin g (Icc A C) (g b).2)
    (k : IsCompact D) (m : D ⊆ {i ∈ Q | (g i).1 ≤ z})
    (l0 : z < w)
    (sx : Tip.SoleTip X (g b).2) (mx : (g b).2 ∈ X)
    (line : ∀ j ∈ Q, (g j).1 < w → (g j).2 ∈ X → (g j).2 = (g b).2)
    (T : Set Z) (pos : 0 < δ) :
    ∃ G, Clearance (g b).2 X (Tip.shadow g D) T δ G := by
  have inc : D ⊆ Icc A C := fun _ t => h.tk.last (m t).1
  refine straight_trace ac h.tk.cont thin k inc sx mx ?_ T pos
  intro i mi
  filter_upwards [h.near _ (m mi).1,(h.tk.cont.fst i (inc mi)).eventually
    (gt_mem_nhds ((m mi).2.trans_lt l0))] with j w lt using line j w lt

end
end Tame.Level

end
