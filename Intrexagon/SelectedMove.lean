module

public import Intrexagon.SingleHeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {a b c d i j k y L l R : ℝ} {m : Mode} {f g : ℝ → Strip} {I P Q : Set ℝ} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
variable {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}
variable {duty : ℝ → Option Bool}
variable {select : ℝ → ℝ → Prop}

def SelectPlan (f : ℝ → Strip) (P Q : Set ℝ) (k : ℝ)
    (select : ℝ → ℝ → Prop) (d : ℝ → Option Bool) :=
  ∀ i ∈ P, ∀ j ∈ Q, Objection f i j → (f i).2.2 = k →
    DirectedAt f P Q d i j ∨ (¬ select i j ∧ d i = none ∧ d j = none)

structure Filtered (m : Mode) (M : Strip ≃ₜ Strip) (f : ℝ → Strip)
    (I P Q V : Set ℝ) (k δ : ℝ) (select : ℝ → ℝ → Prop) : Prop
    extends Cleanup m M f I P Q ∅ (planes V) δ where
  removed : ∀ i ∈ P, ∀ j ∈ Q, Objection (M ∘ f) i j → (f i).2.2 = k → ¬ select i j

theorem SelectSweep.apply_plan (e : SelectSweep m M f I P Q V k δ duty)
    (tk : Ranks f I P Q) (sg : Signed m k)
    (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ)
    (h : SelectPlan f P Q k select duty) :
    Filtered m M f I P Q V k δ select := by
  have still (i) (mi : i ∈ P) (j) (mj : j ∈ Q) (b : Objection (M ∘ f) i j)
      (y : (f i).2.2 = k) : ¬ select i j ∧ duty i = none ∧ duty j = none := by
    obtain ⟨a,g⟩ := e.original mi mj b
    exact (h _ mi _ mj a y).resolve_left (fun u => g (u.moves tk mi mj a y sg c n pos))
  refine ⟨⟨⟨e.appr,e.short,e.keeps.mono subset_union_left,
    fun _ _ i j => e.fixed _ (stop_joint i j) (stop_joint i j),fun _ _ => e.horiz _,
    ?_,fun L R _ => e.thin _ _⟩,e.preserves,e.keeps.mono subset_union_right⟩,
    fun i mi j mj b y => (still i mi j mj b y).1⟩
  intro i mi j mj l a
  have b : Objection (M ∘ f) i j := ⟨l,a⟩
  by_cases y : (f i).2.2 = k
  · obtain ⟨_,u,v⟩ := still i mi j mj b y
    exact ⟨e.point (tk.tk.first mi) u,e.point (tk.tk.last mj) v,notMem_empty _⟩
  have g := (e.original mi mj b).1
  have w : (i,j) ∈ bothTests f P Q := Or.inl (g.tests mi mj)
  exact ⟨e.other w g.2 y,e.other (bothFlip w) g.2.symm (g.on.trans_ne y),notMem_empty _⟩

theorem SelectPlan.move (h : SelectPlan f P Q k select duty)
    (tk : Ranks f I P Q) (sg : Signed m k) (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ M, SelectSweep m M f I P Q V k δ duty ∧ Filtered m M f I P Q V k δ select := by
  obtain ⟨M,e⟩ := jointSweep pos f P Q (stopsAt m f I P Q V k δ duty)
  change SelectSweep m M f I P Q V k δ duty at e
  exact ⟨M,e,e.apply_plan tk sg c n pos h⟩

end
end Tame.Level

end
