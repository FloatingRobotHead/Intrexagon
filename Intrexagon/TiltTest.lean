module

public import Intrexagon.LeanSide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z r : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def Objection (f : ℝ → Strip) (i j : ℝ) :=
  (f j).1 < (f i).1 ∧ (f i).2 = (f j).2

structure Ranks (f : ℝ → Strip) (I P Q : Set ℝ) : Prop where
  tk : Pieces f I P Q
  apart : ∀ i ∈ P, i ∉ closure Q
  back : ∀ j ∈ Q, j ∉ closure P

def UpOK (f : ℝ → Strip) (k : ℝ) (P Q : Set ℝ) (i : ℝ) (s : Bool) :=
  ∀ j ∈ closure Q, Objection f i j → Leans f k P i s ∧ Leans f k Q j (!s)

def DownOK (f : ℝ → Strip) (k : ℝ) (P Q : Set ℝ) (j : ℝ) (s : Bool) :=
  ∀ i ∈ closure P, Objection f i j → Leans f k P i s ∧ Leans f k Q j (!s)

theorem Objection.on (u : Objection f i j) : (f j).2.2 = (f i).2.2 :=
  congrArg Prod.snd u.2.symm

theorem Objection.tests (u : Objection f i j) (mi : i ∈ P) (mj : j ∈ Q) :
    (i,j) ∈ Flow.tests f P Q := ⟨mi,mj,u.1,congrArg Prod.fst u.2⟩

theorem Ranks.map (z : Ranks f I P Q) (M : Strip ≃ₜ Strip) :
    Ranks (M ∘ f) I P Q := ⟨z.tk.mapped M,z.apart,z.back⟩

theorem TwoRanks.map (z : TwoRanks J K p I P Q) (M : Strip ≃ₜ Strip) :
    Ranks (M ∘ Chord.image J K p) I P Q := ⟨z.tk.mapped M,z.apart,z.back⟩

theorem Ranks.objection (z : Ranks f I P Q)
    (h : (i,j) ∈ closure (tests f P Q)) (neq : i ≠ j) (eq : (f i).2 = (f j).2) :
    Objection f i j := by
  have u := z.tk.review.bounds h
  exact ⟨(z.tk.test_limit h).2.2.lt_of_ne
    (fun e => neq (z.tk.inj u.1 u.2 (Prod.ext e.symm eq))),eq⟩

theorem UpOK.germ (h : UpOK f k P Q i s) (z : Ranks f I P Q)
    (mi : i ∈ P) (e : (f i).2.2 = k) : GermSign f (bothTests f P Q) i s := by
  intro j m y
  rw [bothTests,closure_union] at m
  have sep := z.apart _ mi
  have a := m.resolve_right fun v => sep (z.tk.test_limit (flip_limit v)).2.1
  have mj := (z.tk.test_limit a).2.1
  obtain ⟨u,v⟩ := h _ mj (z.objection a (fun g => sep (g.symm ▸ mj)) y)
  have n : ∀ᶠ x in 𝓝 i, x ∉ Q := not_frequently.mp (mt mem_closure_iff_frequently.mpr sep)
  filter_upwards [u.pair v,continuous_fst.continuousAt.tendsto.eventually n] with w t r b
  have q := b.resolve_right fun c => r c.2.1
  exact (t q.1 q.2.1).imp_right fun eq a => (eq a).trans e.symm

theorem DownOK.germ (h : DownOK f k P Q j s) (z : Ranks f I P Q)
    (mj : j ∈ Q) (e : (f j).2.2 = k) : GermSign f (bothTests f P Q) j (!s) := by
  intro i m y
  rw [bothTests,closure_union] at m
  have sep := z.back _ mj
  have a := flip_limit (m.resolve_left fun v => sep (z.tk.test_limit v).1)
  have mi := (z.tk.test_limit a).1
  obtain ⟨u,v⟩ := h _ mi (z.objection a (fun g => sep (g ▸ mi)) y.symm)
  have n : ∀ᶠ x in 𝓝 j, x ∉ P := not_frequently.mp (mt mem_closure_iff_frequently.mpr sep)
  have w : Leans f k P i (!(!s)) := by simpa using u
  filter_upwards [v.pair w,continuous_fst.continuousAt.tendsto.eventually n] with x t r b
  have q := b.resolve_left fun c => r c.1
  exact (t q.2.1 q.1).imp_right fun eq a => (eq a).trans e.symm

end
end Tame.Level

end
