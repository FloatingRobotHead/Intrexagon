module

public import Intrexagon.GermMerge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Sides
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {x : R3} {S : Set R3} {g h : R3 → ℝ} {r : R3 → R3 → ℝ}
variable {d : Plane → R3} {u v : Plane → ℝ} {z : Plane}
open Classical

def label (r : R3 → R3 → ℝ) (g : R3 → ℝ) (x : R3) :=
  if g =ᶠ[𝓝 x] r x then (1:ℝ) else -1

theorem label_eq (e : g =ᶠ[𝓝 x] h) : label r g x = label r h x := by
  unfold label
  rw [show (g =ᶠ[𝓝 x] r x) = (h =ᶠ[𝓝 x] r x) from propext
    ⟨fun w => e.symm.trans w,fun w => e.trans w⟩]

theorem label_nonzero : label r g x ≠ 0 := by unfold label; split <;> norm_num

theorem label_neg (k : Nearby S (r x) x) (m : Nearby S g x) (t : Two S x) :
    label r (-g) x = -label r g x := by
  rcases m.unique (fun _ => t) k with i|i
  · have n : ¬ -g =ᶠ[𝓝 x] r x := fun j => m.distinct (i.trans j.symm)
    simp [label,i,n]
  have n : ¬ g =ᶠ[𝓝 x] r x := fun j => k.distinct (j.symm.trans i)
  have b : -g =ᶠ[𝓝 x] r x := by simpa using i.neg
  simp [label,n,b]

theorem label_unique (k : Nearby S (r x) x) (m : Nearby S g x) (n : Nearby S h x)
    (t : Two S x) (e : label r g x = label r h x) : g =ᶠ[𝓝 x] h := by
  rcases m.unique (fun _ => t) n with l|l
  · exact l
  have b := (label_eq (r:=r) l).trans (label_neg k n t)
  exact (label_nonzero (r:=r) (g:=h) (x:=x) (by linarith)).elim

def Knows (S : Set R3) (d : Plane → R3) (r : R3 → R3 → ℝ)
    (u : Plane → ℝ) (z : Plane) : Prop :=
  ∃ g, Nearby S g (d z) ∧ u =ᶠ[𝓝 z] label r g ∘ d

theorem choices_along (c : Continuous d) (k : ∀ z, Nearby S (r (d z)) (d z))
    (t : ∀ z, Two S (d z)) : Choices (Knows S d r) := by
  have j {g} {z} (m : Nearby S g (d z)) : ∀ᶠ w in 𝓝 z, Nearby S g (d w) :=
    (c.tendsto z).eventually (Filter.Eventually.eventually_nhds m)
  have neg {g} {z} (m : Nearby S g (d z)) :
      -(label r g ∘ d) =ᶠ[𝓝 z] label r (-g) ∘ d :=
    (j m).mono fun w n => (label_neg (k w) n (t w)).symm
  constructor
  · intro z
    exact ⟨_,(j (k z)).mono fun w m => ⟨_,m,.rfl⟩⟩
  · rintro z u v ⟨g,m,e⟩ l
    exact ⟨g,m,l.symm.trans e⟩
  · rintro z u ⟨g,m,e⟩
    exact ⟨-g,Filter.Eventually.mono m (fun _ n => n.neg),e.neg.trans (neg m)⟩
  · rintro z u v ⟨g,m,e⟩ ⟨h,n,l⟩
    have eq {g h : R3 → ℝ} (a : g =ᶠ[𝓝 (d z)] h) :
        label r g ∘ d =ᶠ[𝓝 z] label r h ∘ d :=
      ((c.tendsto z).eventually a.eventuallyEq_nhds).mono fun _ b => label_eq b
    rcases m.unique (fun _ => t z) n with a|a
    · exact Or.inl (e.trans ((eq a).trans l.symm))
    exact Or.inr (e.trans ((eq a).trans ((neg n).symm.trans l.neg.symm)))
  rintro z u ⟨g,m,e⟩ w
  have b : u z = -u z := w.eq_of_nhds
  exact label_nonzero (r:=r) (x:=d z) (g:=g) (e.eq_of_nhds.symm.trans (by linarith))

end
end Tame.Sides

end
