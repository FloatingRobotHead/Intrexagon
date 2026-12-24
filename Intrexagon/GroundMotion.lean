module

public import Intrexagon.GroundGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a b d i j k x y z l r R : ℝ} {f g : ℝ → Strip} {V : Set ℝ} {δ ε : ℝ}
  {M N : Strip ≃ₜ Strip} {u v : Z}

theorem Landing.core (h : Landing f t r R) {i j : ℝ}
    (m : i ∈ Ico t r) (n : j ∈ Ioc r R) (k : (f j).1 < (f i).1) : i ∈ Ioo t r := by
  refine ⟨m.1.lt_of_ne ?_,m.2⟩
  rintro rfl
  exact (h.positive _ ⟨h.cut.1.trans n.1,n.2⟩).not_ge (k.le.trans h.zero.le)

theorem Landing.close (h : Landing f t r R)
    (fr : HalfFrame f t r R t (Ico t r) (Ioc r R) belowPlane)
    (q : (f r).2 = (f t).2) (weak : WeakErrors f (Icc t R) (Ico t r) (Ioc r R))
    (w : ∀ i ∈ Ioo t r, (f i).2 = (f t).2 →
      (∃ j ∈ Icc r R, (f j).2 = (f t).2 ∧ (f j).1 < (f i).1) →
      ∃ V ∈ 𝓝 i, GroundAt f t r R t {t,r} V) :
    ClosedMotion f t r R belowPlane := by
  have sub : ({t,r} : Set ℝ) ⊆ Icc t R :=
    insert_subset h.marks.1 (singleton_subset_iff.mpr h.marks.2)
  apply fr.finish Tip.repaired
  obtain ⟨η,pos,z⟩ := fr.stable
  intro ε a
  obtain ⟨δ,p,l⟩ := exists_between (half_pos (lt_min pos (half_pos a)))
  obtain ⟨M,g,fix,fixed,_⟩ := solo_repair (F := belowPlane) (b:=t) (l:=t) (r:=r) (X:={t,r})
    fr.tk weak h.thin ⟨Or.inl rfl,sub⟩ p h.core
    (fun i mi y j mj e lt => w i mi y ⟨j,Ioc_subset_Icc_self mj,e,lt⟩)
  have sm : Stack.Small M (min η (ε/2)) := fun x =>
    (wall_small g.fixed g.height p x).trans (by linarith)
  have fr' := z M (fun x => (sm x).trans_le (min_le_left _ _)) fix g.thin
  have clear : ((M ∘ f) r).2 ∉ ErrorFootprint (M ∘ f) (Ico t r) (Ioc r R) := by
    have e : ((M ∘ f) r).2 = ((M ∘ f) t).2 := by
      simp only [Function.comp_apply,fixed r (Or.inr rfl),fixed t (Or.inl rfl),q]
    rw [e]
    exact g.clear
  obtain ⟨N,a',s',fix',o,y⟩ := g.frame.open_motion fr' (fun _ => g.clear) clear _ (half_pos a)
  exact ⟨M.trans N,g.approx.trans a',small_pair (fun x => (sm x).trans_le (min_le_right _ _)) s',
    fixed_trans fix fix',o,y⟩

end
end Tame.Level

end
