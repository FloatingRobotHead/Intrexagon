module

public import MultiSurgery

@[expose] public section
namespace WeakSakuma
open Set Function Topology Crossing
noncomputable section

def halfLevel : I := ⟨1/2,by constructor <;> norm_num⟩

theorem lo_zero : lo 0 = 0 := Subtype.ext (zero_div (2:ℝ))
theorem hi_zero : hi 0 = halfLevel :=
  Subtype.ext (congrArg (· / (2:ℝ)) (add_zero 1))

theorem north_in (s : T) : north (s,0) = (s,0,halfLevel) :=
  Prod.ext rfl (Prod.ext lo_zero hi_zero)

theorem north_out (s : T) : north (s,1) = (s,halfLevel,1) :=
  Prod.ext rfl (Prod.ext rfl hi_one)

theorem north_inside (t : I) (z : t ≠ 0) (o : t ≠ 1) :
    0 < lo t ∧ lo t < halfLevel ∧ halfLevel < hi t ∧ hi t < 1 := by
  have h : StrictMono hi := fun a b e =>
    div_lt_div_of_pos_right (add_lt_add_right (show a.val < b.val from e) 1) two_pos
  have p : 0 < t := lt_of_le_of_ne bot_le (Ne.symm z)
  have q : t < 1 := lt_of_le_of_ne le_top o
  exact ⟨lo_zero ▸ lo_strict p,lo_strict q,hi_zero ▸ h p,hi_one ▸ h q⟩

def AtMostTwo {D X : Type*} (f : D → X) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → f x = f y → f x = f z → y = z

theorem AtMostTwo.proj {X : Type} [TopologicalSpace X] {p : Tower.ConnectedCover X}
    (two : p.Two) {D : Type*} {d : D → p.E} (hd : Injective d) :
    AtMostTwo (p.q ∘ d) := by
  intro x y z a b e h
  obtain ⟨u,v,_,_,_,k⟩ := two (p.q (d x))
  rcases k (d x) rfl with i|i <;> rcases k (d y) e.symm with j|j <;>
    rcases k (d z) h.symm with l|l <;>
    first | exact (a (hd (i.trans j.symm))).elim
          | exact (b (hd (i.trans l.symm))).elim
          | exact hd (j.trans l.symm)

end
end WeakSakuma
end
