module

public import ShapePair
public import PathFields

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev FrameField := Bool → StageFrame × ℝ → Space

def observed (G : FrameField) (u : Time) : Field :=
  fun i y => G i ((u,y.1),y.2)

def AdjustedMoves (f : Schedule D.τ) (L : Time → PairLevel) : Prop :=
  ∀ G : FrameField, (∀ i, Continuous (G i)) →
    (∀ i (u : Time) (x : FrameBase D.τ), ∀ r ∈ Icc 0 (lastStation K),
      ‖G i ((u,vertices K D.w x),r)‖ ≤ D.η) →
    ∀ Q : StageFrame → ℝ, Continuous Q →
    (∀ v, Q (0,v) < 0) → (∀ v, 0 < Q (1,v)) →
    ∃ (u : Time) (z : TestPoint D.τ),
      z ∈ (D.vary f (L u)).shifted (observed G u) 1 ∧ Q (u,vertices K D.w z.1) = 0

theorem adjusted_moves (m : Margins K D.ρ D.τ D.σ)
    (hits : HitsAt K (Option Bool) D.ρ D.τ D.σ) (spare : D.η + 2*D.η ≤ D.σ)
    (eC : ∀ i d u, D.C i (topEdge d,u) = D.C i (bottom d,u))
    (f : Schedule D.τ) (L : Time → PairLevel) (cl : Continuous L)
    (signs : ∀ p : FrameBase D.τ, ∀ i u,
      (p.2 i = 0 → growth K D.hw D.hs p i * D.C i p < L u i) ∧
      (p.2 i = 1 → L u i < growth K D.hw D.hs p i * D.C i p)) :
    D.AdjustedMoves f L := by
  intro G cg small Q cq neg posQ
  have cp : Continuous (dropTime (τ := D.τ)) :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (some i)).comp continuous_snd)
  have ct : Continuous (pathTime (τ := D.τ)) := (continuous_apply none).comp continuous_snd
  let frame (z : PathCube D.τ) : StageFrame := (pathTime z,vertices K D.w (dropTime z))
  have cf : Continuous frame := ct.prodMk ((vertices_continuous K D.w).comp cp)
  let eqn : Option Bool → PathCube D.τ → ℝ
    | none => fun z => Q (frame z)
    | some i => fun z =>
      growth K D.hw D.hs (dropTime z) i * D.C i (dropTime z) - L (pathTime z) i
  have ce : ∀ i, Continuous (eqn i)
    | none => cq.comp cf
    | some i => (((growth_continuous K D.hw D.hs i).mul (D.cc i)).comp cp).sub
        ((continuous_apply i).comp (cl.comp ct))
  have periodic (i d u) : eqn i (topEdge d,u) = eqn i (bottom d,u) := by
    cases i <;> simp only [eqn,frame,dropTime,pathTime,vertices_seam,growth_seam,eC]
  have faces (i : Option Bool) (z : PathCube D.τ) :
      (z.2 i = 0 → eqn i z < 0) ∧ (z.2 i = 1 → 0 < eqn i z) := by
    cases i with
    | none =>
      change (z.2 none = 0 → Q (z.2 none,_) < 0) ∧ (z.2 none = 1 → 0 < Q (z.2 none,_))
      exact ⟨fun h => by rw [h]; exact neg _, fun h => by rw [h]; exact posQ _⟩
    | some i =>
      obtain ⟨l,r⟩ := signs (dropTime z) i (pathTime z)
      exact ⟨fun h => sub_neg.mpr (l h), fun h => sub_pos.mpr (r h)⟩
  let R (i : Bool) (z : PathCube D.τ) :=
    (D.vary f (L (pathTime z))).moved (observed G (pathTime z)) 1 i (dropTime z)
  have cr (i) : Continuous (R i).uncurry :=
    ((D.vary_cont f cl i).comp (((ct.prodMk cp).comp continuous_fst).prodMk continuous_snd)).sub
      ((continuous_const_smul (1:ℝ)).comp ((cg i).comp
        ((cf.comp continuous_fst).prodMk continuous_snd)))
  have seam (i d u) : R i (topEdge d,u) = R i (bottom d,u) := by
    funext r
    simp only [R,moved,vary,observed,dropTime,pathTime,vertices_seam]
    rw [pair_periodic K D.hw D.hs _ _ _ _ D.c D.η (f.seam (L (u none)))]
  have bound (i : Bool) (z : PathCube D.τ) (r : ℝ) (hr : r ∈ Icc 0 (lastStation K)) :
      dist (R i z r) (secant K z.1 r) ≤ D.σ := by
    let q := f.q (L (pathTime z))
    let y := pair K D.hw D.hs D.c D.η q.p q.μ q.κ (f.E (L (pathTime z))) i (dropTime z) r
    have baseClose : dist y (secant K z.1 r) ≤ 2*D.η := by
      unfold y pair secant
      exact close D.he _ _ _ _ _ _ _ _ _ _ _
    apply (dist_triangle _ y _).trans
    refine (add_le_add ?_ baseClose).trans spare
    change dist (y - (1:ℝ) • G i (frame z,r)) y ≤ D.η
    rw [dist_comm,dist_eq_norm,sub_sub_cancel,one_smul]
    exact small i (pathTime z) (dropTime z) r hr
  obtain ⟨T,cT,eT,nT,pick⟩ := glue_fields K m R cr seam bound
  obtain ⟨z,a,b,r,s,zeros,redA,blueB,hr,hs,ha,hb,rest⟩ :=
    hits T cT eT nT eqn ce periodic (fun i z => (faces i z).1) (fun i z => (faces i z).2)
  obtain ⟨redHit,blueHit⟩ := pick z a b r s redA blueB hr hs ha hb
  obtain ⟨gap,apart⟩ := m.separate z.1 a b r s redA blueB
    (by rw [← ha]; exact nT z r hr) (by rw [← hb]; exact nT z s hs)
  exact ⟨pathTime z,(dropTime z,a,b,r,s),
    ⟨fun i => sub_eq_zero.mp (zeros (some i)),gap,apart,hr,hs,redHit,blueHit,rest⟩,zeros none⟩

end
end Tame.Ray.Box.ConeTest

end
