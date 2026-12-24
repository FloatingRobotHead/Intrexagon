module

public import Intrexagon.HalfOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Turn Set
noncomputable section

structure HalfRoof (M O : Set Strip) (r : ℝ) (a b : Z → ℝ) : Prop where
  ca : Continuous a
  cb : Continuous b
  bot : ∀ u ∈ disk, -1 ≤ a u
  above : ∀ u ∈ disk, a u < b u
  top : ∀ u ∈ disk, b u ≤ 0
  eq : ∀ u ∈ disk, b u = 0 ↔ ‖u‖ ≤ r
  inside : ∀ p ∈ M, a p.2 ≤ p.1 ∧ p.1 ≤ b p.2
  strict : ∀ p ∈ M, p ∉ O → a p.2 < p.1 ∧ (p.1 < b p.2 ∨ ‖p.2‖ < r)
  outside : ∀ p ∈ O, p ∉ M → p.1 < a p.2 ∨ b p.2 < p.1
  rim : ∀ p ∈ O, p.1 ≤ a p.2 ∨ b p.2 ≤ p.1

variable {M O A C : Set Strip} {r : ℝ}

theorem HalfSplit.roofs (s : HalfSplit M O A C r) (h : HalfOrder M O) (pos : 0 < r) :
    ∃ a b, HalfRoof M O r a b := by
  obtain ⟨a,b,ca,cb,l,u,w⟩ := s.ord.roofs s.ca (h.cm.union (joinFace_compact _)) s.cc
    ((cap_exists _).mono s.bottom) ((cap_exists _).mono s.top) disk_compact
  have high (v : Z) (m : v ∈ disk) : ((0:ℝ),v) ∈ C := s.top (cap_mem.mpr ⟨rfl,m⟩)
  refine ⟨a,b,ca,cb,?_,w,?_,?_,?_,?_,?_,?_⟩
  · exact fun v m => (l.1 (-1,v) (s.bottom (cap_mem.mpr ⟨rfl,m⟩))).1
  · exact fun v m => (u.2 _ (high v m)).1
  · intro v m
    constructor
    · intro eq
      rcases (u.2 _ (high v m)).2 eq with left | (inner | face)
      · exact False.elim (disjoint_left.mp s.ord.gap left (high _ m))
      · have z : v = 0 := h.zero _ inner rfl
        rw [z,norm_zero]
        exact pos.le
      exact face.2
    intro hv
    exact u.touch (Or.inr (Or.inr ⟨rfl,hv⟩)) (high v m)
  · exact fun p hp => ⟨(l.2 _ (Or.inl (Or.inl hp))).1,(u.1 _ (Or.inr (Or.inl hp))).1⟩
  · intro p hp no
    have absent : p ∉ A := by
      intro e
      rcases s.low e with f|f
      · exact (abs_lt.mp (box_open.mp (h.mid _ hp)).1).1.ne (cap_mem.mp f).1.symm
      exact no f
    refine ⟨l.lt_right (Or.inl (Or.inl hp)) absent,?_⟩
    by_cases eq : p ∈ C
    · have hit : p ∈ cap 0 := (s.rim eq).resolve_right no
      right
      rw [h.zero p hp (cap_mem.mp hit).1,norm_zero]
      exact pos
    exact Or.inl (u.lt_left (Or.inr (Or.inl hp)) eq)
  · intro p hp no
    have off : p ∉ M ∪ joinFace r := by
      rintro (inn|inn)
      · exact no inn
      exact (h.outside p hp).2.ne inn.1
    rcases s.outer hp with x|x
    · exact Or.inl (l.lt_left x (by
        rintro (m|m)
        · exact off m
        exact disjoint_left.mp s.ord.gap x m))
    exact Or.inr (u.lt_right x (by
      rintro (m|m)
      · exact disjoint_left.mp s.ord.gap m x
      exact off m))
  intro p hp
  rcases s.outer hp with x|x
  · exact Or.inl (l.1 _ x).1
  exact Or.inr (u.2 _ x).1

theorem HalfOrder.roofs (h : HalfOrder M O) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r ≤ d → ∃ a b, HalfRoof M O r a b := by
  obtain ⟨d,dp,s⟩ := h.split
  refine ⟨d,dp,fun r p m => ?_⟩
  obtain ⟨A,C,w⟩ := s r m
  exact w.roofs h p

end
end Tame.Stack

end
