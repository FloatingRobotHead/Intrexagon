module

public import Alternating

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Split
open Set Box
noncomputable section

abbrev TestPoint (τ : ℝ) := FrameBase τ × Time × Time × ℝ × ℝ

def contactSet (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (ρ σ : ℝ) (C : Bool → FrameBase τ → ℝ) (level : Bool → ℝ)
    (R : Bool → FrameBase τ → ℝ → Space) : Set (TestPoint τ) :=
  {z | let x := z.1
       let a := z.2.1
       let b := z.2.2.1
       let r := z.2.2.2.1
       let s := z.2.2.2.2
       (∀ i, growth K hw hs x i * C i x = level i) ∧
       Gaps x.1 a b σ ∧ σ ≤ |r-s| ∧
       r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
       R false x r = travel K (x.1,a) ∧
       R true x s = travel K (x.1,b) ∧
       ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) x.1 r ∧
       ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) x.1 s}

def RawTest (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (ρ σ c η p μ : ℝ) (κ : Time) (E : Errors τ) (C : Bool → FrameBase τ → ℝ)
    (level : Bool → ℝ) : Set (TestPoint τ) :=
  contactSet K hw hs ρ σ C level (pair K hw hs c η p μ κ E)

def testWindow (K : Knot) (τ : ℝ) : Set (TestPoint τ) :=
  univ ×ˢ univ ×ˢ univ ×ˢ Icc 0 (lastStation K) ×ˢ Icc 0 (lastStation K)

theorem compact_testWindow (K : Knot) (τ : ℝ) : IsCompact (testWindow K τ) :=
  isCompact_univ.prod (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)))

theorem contact_closed {X : Type} [TopologicalSpace X] (K : Knot) {τ w : ℝ}
    (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2) (ρ σ : ℝ)
    (C : Bool → FrameBase τ → ℝ) (cc : ∀ i, Continuous (C i))
    {z : X → TestPoint τ} (c : Continuous z) {L : X → Bool → ℝ} (cl : Continuous L)
    {R : X → Bool → FrameBase τ → ℝ → Space}
    (cm : ∀ i, ∀ {r : X → ℝ}, Continuous r → Continuous (fun x => R x i (z x).1 (r x))) :
    IsClosed {x | z x ∈ contactSet K hw hs ρ σ C (L x) (R x)} := by
  have cx := c.fst
  have cz := cx.fst
  have ct := cz.snd.subtype_val
  have ca := c.snd.fst
  have cb := c.snd.snd.fst
  have cr := c.snd.snd.snd.fst
  have cs := c.snd.snd.snd.snd
  have cp := continuous_progress (K := range K.curve) (secant_continuous K ht)
  have ch (i) := ((growth_continuous K hw hs i).mul (cc i)).comp cx
  simp only [contactSet,mem_ofPred_eq]
  simp only [Gaps,ofPred_and,ofPred_forall]
  refine (isClosed_iInter (fun i => isClosed_eq (ch i) ((continuous_apply i).comp cl))).inter ?_
  refine (IsClosed.inter (isClosed_le continuous_const ca.subtype_val)
    (IsClosed.inter (isClosed_le continuous_const (ct.sub ca.subtype_val))
      (IsClosed.inter (isClosed_le continuous_const (cb.subtype_val.sub ct))
        (isClosed_le continuous_const (continuous_const.sub cb.subtype_val))))).inter ?_
  refine (isClosed_le continuous_const (cr.sub cs).abs).inter ?_
  refine (isClosed_Icc.preimage cr).inter ((isClosed_Icc.preimage cs).inter ?_)
  refine (isClosed_eq (cm false cr) ((travel_continuous K).comp (cz.prodMk ca))).inter ?_
  refine (isClosed_eq (cm true cs) ((travel_continuous K).comp (cz.prodMk cb))).inter ?_
  have g := isClosed_le (continuous_const (y := ρ^2/2)) (cp.comp (cz.prodMk cr))
  have j := isClosed_le (continuous_const (y := ρ^2/2)) (cp.comp (cz.prodMk cs))
  simpa only [Function.comp_def,Function.uncurry] using! g.inter j

set_option maxHeartbeats 1200000 in
theorem raw_compact (K : Knot) {τ w : ℝ} (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (ρ σ : ℝ) {c : ℝ} (hc : 0 < c) (η p μ : ℝ) (κ : Time)
    (E : Errors τ) (ce : ∀ i, Continuous (E i).uncurry)
    (C : Bool → FrameBase τ → ℝ) (cc : ∀ i, Continuous (C i)) (level : Bool → ℝ) :
    IsCompact (RawTest K hw hs ρ σ c η p μ κ E C level) := by
  apply (compact_testWindow K τ).of_isClosed_subset
  · apply contact_closed (X := TestPoint τ) K ht hw hs ρ σ C cc (z := id) continuous_id
      (L := fun _ => level) continuous_const (R := fun _ => pair K hw hs c η p μ κ E)
    intro i r hr
    have ce' : Continuous (fun z : TestPoint τ => z.1) := continuous_fst
    simpa only [Function.comp_def,Function.uncurry,id_eq] using!
      (pair_cont K hw hs p μ κ E ht hc η ce i).comp (ce'.prodMk hr)
  intro z hz
  exact ⟨mem_univ _,mem_univ _,mem_univ _,hz.2.2.2.1,hz.2.2.2.2.1⟩

end
end Tame.Ray.Split

end
