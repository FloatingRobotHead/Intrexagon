module

public import Intrexagon.SignStops

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {t a b d i j z : ℝ} {m : Mode} {f g : ℝ → Strip} {I P Q : Set ℝ} {F : Set Strip}
  {δ : ℝ} {u v : Z}
variable {s : Bool} {duty : ℝ → ℝ → Option Bool} {E : Set Flow.Times}

def GermSign (f : ℝ → Strip) (E : Set Flow.Times) (i : ℝ) (s : Bool) : Prop :=
  ∀ j, (i,j) ∈ closure E → (f i).2 = (f j).2 →
    ∀ᶠ w in 𝓝 (i,j), w ∈ E →
      weight s * ((f w.2).2.2 - (f w.1).2.2) ≤ 0 ∧
        ((f w.1).2.2 = (f w.2).2.2 → (f w.1).2.2 = (f i).2.2)

theorem GermSign.safe (h : GermSign f E i s) : safeSign f E i (weight s) :=
  fun j m e => (h j m e).mono fun _ g t => (g t).1

theorem denied_limit (v : Review f I E) (u : (i,j) ∈ closure (denied f m E duty s)) :
    (i,j) ∈ closure E ∧ (f i).2 = (f j).2 := by
  have sub : denied f m E duty s ⊆ E := fun _ a => a.1
  have t := closure_mono sub u
  have h : Tendsto (Prod.map f f) (𝓝[I ×ˢ I] (i,j)) (𝓝 (f i,f j)) :=
    (v.cont.prodMap v.cont) _ (v.bounds t)
  have often : ∃ᶠ w in 𝓝[I ×ˢ I] (i,j), w ∈ denied f m E duty s :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp u).mono
      fun _ a => ⟨a,v.inside (sub a)⟩)
  exact ⟨t,tendsto_nhds_unique_of_frequently_eq h.fst_nhds.snd_nhds h.snd_nhds.snd_nhds
    (often.mono fun _ a => a.2.1)⟩

theorem GermSign.permit (h : GermSign f (bothTests f P Q) i s) (tk : Pieces f I P Q)
    (mi : i ∈ I) (away : i ∉ closure P ∩ closure Q) (sg : Signed m (f i).2.2)
    (d : ∀ᶠ a in 𝓝 i, duty (f i).2.2 a = some s) :
    f i ∉ forbidden f m P Q duty s := by
  rintro (⟨a,u,z⟩|⟨⟨a,b⟩,u,z⟩)
  · obtain rfl : a = i := tk.inj (closure_minimal tk.first tk.comp.isClosed u.1) mi z
    exact away u
  obtain ⟨t,e⟩ := denied_limit (pairedReview tk) u
  obtain rfl : a = i := tk.inj ((pairedReview tk).bounds t).1 mi z
  obtain ⟨w,hw,g,v⟩ := ((mem_closure_iff_frequently.mp u).and_eventually
    ((h _ t e).and (continuous_fst.continuousAt.tendsto.eventually d))).exists
  apply hw.2.2
  rw [(g hw.1).2 (congrArg Prod.snd hw.2.1)]
  exact ⟨sg,v⟩

theorem GermSign.free (h : GermSign f (bothTests f P Q) i s) (tk : Pieces f I P Q)
    (mi : i ∈ I) (away : i ∉ closure P ∩ closure Q) (sg : Signed m (f i).2.2)
    (d : ∀ᶠ a in 𝓝 i, duty (f i).2.2 a = some s)
    (cf : IsClosed F) (off : f i ∉ F) (pos : 0 < δ) :
    ¬ Obstacle (signStops f m P Q duty F δ) (events f (bothTests f P Q)) s (f i) := by
  refine not_or.mpr ⟨?_,(pairedReview tk).noRisk mi (weight_ne s) h.safe⟩
  have cl : IsClosed (signStops f m P Q duty F δ s) :=
    (cf.union (still_closed _ _)).union (broaden_closed _ _)
  rw [cl.closure_eq]
  refine not_or.mpr ⟨not_or.mpr ⟨off,?_⟩,
    broaden_off (forbidden_closed tk _ _ _) (h.permit tk mi away sg d) sg⟩
  rintro ⟨rfl,v⟩
  rw [signed_plane sg,abs_zero] at v
  exact pos.not_ge v

end
end Tame.Level

end
