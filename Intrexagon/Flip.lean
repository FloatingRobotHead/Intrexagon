module

public import Intrexagon.Horizontal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Horizontal
open Filter Topology Set
noncomputable section

def rev (t : Pt) : Pt := (t.1,-t.2)
def reflected (V : Set Pt) : Set Pt := rev ⁻¹' V
def reflectedMark (A : Set Pt) : Set Pt := (fun y : Pt => -y) ⁻¹' A

variable {V A B C D : Set Pt} {a b c d t : Pt}

@[simp] theorem den_rev (t a : Pt) : den (rev t) (-a) = den t a := by simp [den,rev]
@[simp] theorem num_rev (t a : Pt) : num (rev t) (-a) = -num t a := by
  simp [num,rev]; ring
@[simp] theorem precedes_rev (t a b : Pt) :
    precedes (rev t) (-a) (-b) ↔ precedes t b a := by simp [precedes]
@[simp] theorem area_rev (c d a : Pt) : area (-d) (-c) (-a) = -area c d a := by
  simp [area]; ring

theorem Good.reverse (h : Good t a b c d) : Good (rev t) (-b) (-a) (-d) (-c) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simpa using h.pb
  · simpa using h.pa
  · simpa using h.pd
  · simpa using h.pc
  · simpa using h.ac
  · simpa using h.ba
  · simpa using h.db
  · simpa using h.high
  · simpa using h.low

theorem Solved.unreverse (h : Solved (reflected V) (reflectedMark B)
    (reflectedMark A) (reflectedMark D) (reflectedMark C)) :
    Solved V A B C D := by
  obtain ⟨t,ht,b,hb,a,ha,d,hd,c,hc,g⟩ := h
  exact ⟨rev t,ht,-a,ha,-b,hb,-c,hc,-d,hd,g.reverse⟩

theorem Pivot.reverse (v : Pivot V) : Pivot (reflected V) := by
  refine ⟨by simpa [reflected,rev] using v.initial,?_⟩
  intro U h
  have ng : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  filter_upwards [v.right _ (ng h)] with s hs
  obtain ⟨e,he,p⟩ := hs
  exact ⟨-e,he,by simpa [reflected,rev] using p⟩

theorem neg_mem (h : a ∈ A) : -a ∈ reflectedMark A := by simpa [reflectedMark] using h

theorem Movable.reverse (h : Movable A a) : Movable (reflectedMark A) (-a) := by
  have ng : Tendsto (fun y : Pt => -y) (𝓝 a) (𝓝 (-a)) := continuous_neg.tendsto _
  constructor
  · rw [frequently_iff]
    intro U hU
    obtain ⟨y,uy,hy⟩ := frequently_iff.mp h.2 (ng hU)
    exact ⟨-y,uy,neg_mem hy.1,by simpa using hy.2⟩
  · rw [frequently_iff]
    intro U hU
    obtain ⟨y,uy,hy⟩ := frequently_iff.mp h.1 (ng hU)
    exact ⟨-y,uy,neg_mem hy.1,by simpa using hy.2⟩

end
end Tame.Horizontal

end
