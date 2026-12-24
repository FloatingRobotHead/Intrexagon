module

public import ConeTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Metric
noncomputable section
variable (K : Knot) {τ σ : ℝ}

theorem glue_fields {A : Type} [TopologicalSpace A] {ρ : ℝ} (m : Margins K ρ τ σ) :
      ∀ R : Bool → Base τ × A → ℝ → Space, (∀ i, Continuous (R i).uncurry) →
      (∀ i d u, R i (topEdge d,u) = R i (bottom d,u)) →
      (∀ i p, ∀ t ∈ Icc 0 (lastStation K), dist (R i p t) (secant K p.1 t) ≤ σ) →
      ∃ S : Base τ × A → ℝ → Space, Continuous S.uncurry ∧
      (∀ d u, S (topEdge d,u) = S (bottom d,u)) ∧
      (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (S p t) (secant K p.1 t) ≤ σ) ∧
      ∀ (p : Base τ × A) (a b : Time) (r s : ℝ), (p.1,a) ∈ red τ → (p.1,b) ∈ blue τ →
        r ∈ Icc 0 (lastStation K) → s ∈ Icc 0 (lastStation K) →
        S p r = travel K (p.1,a) → S p s = travel K (p.1,b) →
        R false p r = travel K (p.1,a) ∧ R true p s = travel K (p.1,b) := by
  obtain ⟨F,cF,bounds,pick⟩ := m.selector
  intro R cR eR near
  let w (p : Base τ × A) (r : ℝ) := F (fieldKey K p.1 (secant K p.1 r))
  have cw : Continuous w.uncurry := by
    have g : Continuous (fun p : (Base τ × A) × ℝ => (p.1.1,p.2)) := continuous_fst.fst.prodMk continuous_snd
    have q := (secant_continuous K m.tau_pos).comp g
    have a : Continuous (fun p : (Base τ × A) × ℝ => K.curve p.1.1.1.val) :=
      K.continuous.comp continuous_fst.fst.fst.subtype_val
    have b : Continuous (fun p : (Base τ × A) × ℝ => p.1.1.2.val) := continuous_fst.fst.snd.subtype_val
    simpa only [Function.comp_def,Function.uncurry,w,fieldKey,first] using! cF.comp (a.prodMk (b.prodMk q))
  let S (p : (Base τ × A)) (r : ℝ) := (1-w p r) • R false p r + w p r • R true p r
  have cS : Continuous S.uncurry := by
    have c := (((continuous_const (y := (1:ℝ))).sub cw).smul (cR false)).add (cw.smul (cR true))
    simpa only [Function.uncurry,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,S] using! c
  have eS (d : Icc τ (1-τ)) (u : A) :
      S (topEdge d,u) = S (bottom d,u) := by
    funext r
    have ew : w (topEdge d,u) r = w (bottom d,u) r := by
      change F (first K (topEdge d), d.val, secant K (topEdge d) r) =
        F (first K (bottom d), d.val, secant K (bottom d) r)
      rw [first_periodic, secant_periodic K d]
    simp only [S,ew,eR]
  have close (p : Base τ × A) (r : ℝ) (hr : r ∈ Icc 0 (lastStation K)) :
      dist (S p r) (secant K p.1 r) ≤ σ := by
    have hw : w p r ∈ Icc (0 : ℝ) 1 := bounds _
    exact (convex_closedBall (secant K p.1 r) σ)
      (show R false p r ∈ closedBall (secant K p.1 r) σ from near false p r hr)
      (show R true p r ∈ closedBall (secant K p.1 r) σ from near true p r hr)
      (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel _ _)
  refine ⟨S,cS,eS,close,?_⟩
  intro p a b r s ha hb hr hs' hitA hitB
  have le : σ ≤ 2*σ := by rw [two_mul]; exact le_add_of_nonneg_right m.sigma_pos.le
  have er : w p r = 0 := (pick p.1 a b ha hb _).1
    (by rw [← hitA,dist_comm]; exact (close p r hr).trans le)
  have eb : w p s = 1 := (pick p.1 a b ha hb _).2
    (by rw [← hitB,dist_comm]; exact (close p s hs').trans le)
  exact ⟨by simpa [S,er] using hitA,by simpa [S,eb] using hitB⟩

theorem capture_width (ht : 0 < τ) {lo hi : ℝ} (pos : 0 < lo) (small : hi < 3/4) :
    ∃ (δ : ℝ) (hd : 0 < δ) (hs : δ < 1/2), Captures K τ lo hi δ ∧
      ∀ p : FrameBase τ, ∀ i : Bool, ∀ c ∈ Icc (3/4 : ℝ) (5/4),
        (p.2 i = 0 → growth K hd hs p i * c < lo) ∧
        (p.2 i = 1 → hi < growth K hd hs p i * c) := by
  obtain ⟨δ,hd,hs,sign⟩ := gap_faces K pos small
  have boundsAt {v : ℝ} (hv : 0 < v) (hv' : v < 1/2) (x : FrameBase τ) (i : Bool)
      (c : ℝ) (hc : c ∈ Icc (3/4 : ℝ) (5/4)) :
      (gap v x i ≤ δ → growth K hv hv' x i * c < lo) ∧
      (1-δ ≤ gap v x i → hi < growth K hv hv' x i * c) := by
    have h := gap_mem hv' x i
    exact sign (wz K hv hv' x) _ (start_mem ht x i) (gap v x i)
      ⟨hv.le.trans h.1,h.2.trans (sub_le_self _ hv.le)⟩ c hc
  refine ⟨δ,hd,hs,?_,?_⟩
  · intro v hv hv' x i c hc level
    have u := boundsAt hv hv' x i c hc
    exact ⟨(lt_of_not_ge (fun h => (u.1 h).not_ge level.1)).le,
      (lt_of_not_ge (fun h => (u.2 h).not_ge level.2)).le⟩
  intro p i c hc
  have u := boundsAt hd hs p i c hc
  exact ⟨fun e => u.1 (by simp [gap,e]), fun e => u.2 (by simp [gap,e]; linarith)⟩

end
end Tame.Ray.Box

end
