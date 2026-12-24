module

public import Intrexagon.ShortRegion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {A b C e p L t R i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot}
variable {Y : Set ℝ} {x y z a d l r : ℝ}
variable {g : ℝ → Strip} {u : Z} {X : Set Z} {w ρ : ℝ}

theorem PreparedTip.room (h : PreparedTip J K p L t R A b C f g P Q Y F) :
    ∃ z w, (g b).1 ∈ Ioo z w ∧
      (∀ s ∈ P, (g s).2 = (g b).2 → (g s).1 < z) ∧
      (∀ s ∈ visits g (Icc A C) (g b).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w) ∧
      (∀ᶠ v in 𝓝 (g b).2, ∀ y ∈ Ioo z w, (y,v) ∉ F) := by
  obtain ⟨a,p,y⟩ := h.buffer
  have n := h.frame.closed.isOpen_compl.mem_nhds h.frame.avoid
  rw [← Prod.eta (g b),nhds_prod_eq] at n
  obtain ⟨V,d,U,o,e⟩ := mem_prod_iff.mp n
  obtain ⟨x,r,⟨xb,br⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem d (lt_mem_nhds p))
  have k := dense_iff_exists_between.mp (Tip.free_dense h.frame (g b).2)
  obtain ⟨z,l,xz,zb⟩ := k x _ xb
  obtain ⟨w,q,bw,wr⟩ := k _ r br
  refine ⟨z,w,⟨zb,bw⟩,fun i m v => (y i m v).trans (s (show z ∈ Ioo x r from
    ⟨xz,zb.trans br⟩)).2,?_,?_⟩
  · intro i v m
    rw [closure_Ioo (zb.trans bw).ne] at m
    exact ⟨m.1.lt_of_ne (l _ v.1 v.2).symm,m.2.lt_of_ne (q _ v.1 v.2)⟩
  filter_upwards [o] with u m v j
  exact e (show (v,u) ∈ V ×ˢ U from ⟨(s ⟨xz.trans j.1,j.2.trans wr⟩).1,m⟩)

theorem tip_disk {D V : Set ℝ} (k : IsCompact D) (c : ContinuousOn g D) (o : IsOpen V)
    (m : (g b).1 ∈ Ioo z w)
    (side : ∀ i ∈ D, i ≠ b → (g i).2 = (g b).2 → (g i).1 ∈ V)
    (tip : ∀ᶠ s in 𝓝[D] b, (g s).2 ∈ X) :
    ∃ ρ > 0, ∀ i ∈ D, (g i).2 ∈ ball (g b).2 ρ →
      (g i).1 ∈ V ∨ ((g i).1 ∈ Ioo z w ∧ (g i).2 ∈ X) := by
  apply Tip.localize k c.snd
  intro i p eq
  by_cases e : i = b
  · subst i
    filter_upwards [tip,(c.fst _ p).eventually (isOpen_Ioo.mem_nhds m)]
      with s x y using Or.inr ⟨y,x⟩
  filter_upwards [(c.fst i p).eventually (o.mem_nhds (side _ p e eq))] with j l using Or.inl l

theorem lift_tip {E T : Set Z} (c : ContinuousOn g (Icc A C))
    (k : ∀ s ∈ visits g (Icc A C) (g b).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w)
    (plan : ∀ γ > 0, ∃ G, Clearance (g b).2 X E T γ G ∧ G (g b).2 ∉ T)
    (safe : ∀ᶠ v in 𝓝 (g b).2, ∀ y ∈ Ioo z w, (y,v) ∉ F) (pa : 0 < a) (pd : 0 < d) :
    ∃ γ ρ G M, Align g (Icc A C) univ (Ioo z w) F (g b).2 γ ρ G M ∧
      0 < γ ∧ γ < a ∧ γ < d ∧ Clearance (g b).2 X E T γ G ∧ G (g b).2 ∉ T := by
  let B := visits g (Icc A C) (g b).2
  let W := {s ∈ B | (g s).1 ∈ closure (Ioo z w)}
  have cp : IsCompact B := visits_compact isCompact_Icc c _
  have v : IsCompact W := cp.of_isClosed_subset
    ((c.fst.mono (fun _ m => (show _ ∈ B from m).1)).preimage_isClosed_of_isClosed
      cp.isClosed isClosed_closure) (fun _ m => m.1)
  obtain ⟨p,ρ,t⟩ := band_window (L := univ) c isCompact_Icc v (fun _ m => m.1)
    (fun _ _ => univ_mem) isOpen_Ioo (fun _ m => k _ m.1 m.2) (fun _ m y => ⟨m,y⟩)
  obtain ⟨r,q,room⟩ := Metric.mem_nhds_iff.mp safe
  obtain ⟨γ,d0,s⟩ := exists_between (lt_min (lt_min t.pos pa) (lt_min q pd))
  obtain ⟨⟨x,y⟩,j,e⟩ := (lt_min_iff.mp s).imp lt_min_iff.mp lt_min_iff.mp
  obtain ⟨G,H,o⟩ := plan _ d0
  obtain ⟨M,p⟩ := t.lift d0 x (fun _ z => room (ball_subset_ball j.le z)) H.approx H.support
  exact ⟨γ,ρ,G,M,p,d0,y,e,H,o⟩

end
end Tame.Level

end
