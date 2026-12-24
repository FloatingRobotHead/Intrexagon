module

public import Intrexagon.SelectedMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j k x y z l : ℝ} {m : Mode} {f g : ℝ → Strip}
  {I P Q : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {h : ℝ → ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}
variable {duty : ℝ → Option Bool}
variable {select : ℝ → ℝ → Prop}

theorem Filtered.old (u : Filtered m M f I P Q V k δ select) (mi : i ∈ P)
    (mj : j ∈ Q) (b : Objection (M ∘ f) i j) :
    M (f i) = f i ∧ M (f j) = f j ∧ Objection f i j := by
  obtain ⟨x,y,_⟩ := u.remains _ mi _ mj b.1 b.2
  exact ⟨x,y,by simpa only [Objection,Function.comp_apply,x,y] using b⟩

theorem Filtered.finish (u : Filtered m M f I P Q V k δ select)
    (a : ∀ i ∈ P, ∀ j ∈ Q, Objection f i j → (f i).2.2 = k → select i j) :
    Cleanup m M f I P Q {k} (planes V) δ := by
  refine ⟨⟨u.appr,u.short,u.fixed,fun _ => u.lock (empty_subset _),u.horiz,?_,u.thin⟩,
    u.preserves,u.still⟩
  intro i mi j mj l y
  have b : Objection (M ∘ f) i j := ⟨l,y⟩
  obtain ⟨x,z,v⟩ := u.old mi mj b
  exact ⟨x,z,fun e => u.removed _ mi _ mj b e (a i mi j mj v e)⟩

theorem Filtered.then_finish (u : Filtered m M f I P Q V k (δ/2) select)
    (v : Cleanup m N (M ∘ f) I P Q {k} (planes V) (δ/2)) :
    Cleanup m (M.trans N) f I P Q {k} (planes V) δ :=
  u.toCleanup.join v Subset.rfl subset_union_right (empty_subset _) Subset.rfl

def Entire (f : ℝ → Strip) (P Q : Set ℝ) (k : ℝ) (d : ℝ → Option Bool) :=
  ∀ i ∈ P, ∀ j ∈ Q, Objection f i j → (f i).2.2 = k → DirectedAt f P Q d i j

theorem Entire.move (h : Entire f P Q k duty)
    (tk : Ranks f I P Q) (sg : Signed m k) (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ M, Cleanup m M f I P Q {k} (planes V) δ := by
  have q : SelectPlan f P Q k (fun _ _ => True) duty := fun _ a _ b x y => .inl (h _ a _ b x y)
  obtain ⟨M,_,g⟩ := q.move tk sg c n pos
  exact ⟨M,g.finish fun _ _ _ _ _ _ => trivial⟩

theorem TwoRanks.entire (v : TwoRanks J K p I P Q) (sg : Signed m k)
    (plan : ∀ M, Retains M k → ∃ d, ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i →
      ordinate J K p i = k → DirectedAt (M ∘ Chord.image J K p) P Q d i j) :
    ClearLevel J K p m I P Q k := by
  intro M u V c n δ pos
  obtain ⟨d,h⟩ := plan M u
  have q : Entire (M ∘ Chord.image J K p) P Q k d := by
    intro i mi j mj b e
    obtain ⟨z,a⟩ := u.bond (v.live _ (v.tk.first mi)) (v.live _ (v.tk.last mj)) b e
    exact h i mi j mj z a
  exact q.move (v.map M) sg c n pos

end
end Tame.Level

end
