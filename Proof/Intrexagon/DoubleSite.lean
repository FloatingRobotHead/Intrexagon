module

public import Intrexagon.DisjointRepairs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

variable {A b C e i j l r δ : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {u : Z} {M : Strip ≃ₜ Strip}
variable {a d : ℝ} {N : Strip ≃ₜ Strip}

def Edges (P : Set ℝ) (b d : ℝ) :=
  ∀ i ∈ P, ∃ a c, a < c ∧ Icc a c ⊆ P ∧ Icc a c ∈ 𝓝[P] i ∧
    (i = b → a = b ∨ c = b) ∧ (i = d → a = d ∨ c = d)

theorem Edges.swap (e : Edges P b d) : Edges P d b := by
  intro i m
  obtain ⟨x,y,l,s,n,u,v⟩ := e i m
  exact ⟨x,y,l,s,n,v,u⟩

theorem Edges.windows (e : Edges P b d) : Windows f P b := by
  intro i m _
  obtain ⟨x,y,l,s,n,u,_⟩ := e i m
  exact ⟨x,y,l,s,n,u⟩

structure DoubleSite (f : ℝ → Strip) (A C : ℝ) (P Q : Set ℝ) (b d : ℝ) : Prop where
  cut : b ∈ Ioo A C
  cut' : d ∈ Ioo A C
  ne : b ≠ d
  tk : Pieces f (Icc A C) P Q
  thin : ∀ v, Thin f (Icc A C) v
  cp : IsCompact P
  cq : IsCompact Q
  both : b ∈ P ∩ Q
  both' : d ∈ P ∩ Q
  p : Edges P b d
  q : Edges Q b d
  meet : ∀ i ∈ P, i ∈ Q → i = b ∨ i = d
  cover : Icc A C ⊆ P ∪ Q
  ord : WholeBefore f (Omit P b d) (Omit Q b d)

theorem DoubleSite.junction (h : DoubleSite f A C P Q b d) : Junction f A C P Q b d :=
  ⟨h.cut,h.tk,h.thin,h.cp,h.cq,h.both,⟨h.p.windows,h.q.windows⟩,h.meet,h.cover,h.ord⟩

theorem omit_swap (D : Set ℝ) (b d : ℝ) : Omit D b d = Omit D d b := by
  ext i
  simp only [Omit,mem_ofPred_eq,and_comm]

theorem DoubleSite.swap (h : DoubleSite f A C P Q b d) : DoubleSite f A C P Q d b :=
  ⟨h.cut',h.cut,h.ne.symm,h.tk,h.thin,h.cp,h.cq,h.both',h.both,h.p.swap,h.q.swap,
    fun _ p q => (h.meet _ p q).symm,h.cover,by rw [omit_swap P,omit_swap Q]; exact h.ord⟩

theorem DoubleSite.invert (h : DoubleSite f A C P Q b d) : DoubleSite (-f) A C Q P b d := by
  have g := h.tk.mapped turn
  refine ⟨h.cut,h.cut',h.ne,⟨g.comp,g.cont,g.inj,g.last,g.first⟩,?_,h.cq,h.cp,
    And.symm h.both,And.symm h.both',h.q,h.p,fun _ q p => h.meet _ p q,
    fun _ m => (h.cover m).symm,reverse_order h.ord⟩
  intro v i mi j mj ij ei ej
  obtain ⟨w,mw,a⟩ := h.thin (-v) _ mi _ mj ij
    (by rw [← ei]; exact (neg_neg _).symm) (by rw [← ej]; exact (neg_neg _).symm)
  exact ⟨w,mw,fun t => a (by rw [← t]; exact (neg_neg _).symm)⟩

theorem DoubleSite.move (h : DoubleSite f A C P Q b d)
    (t : ∀ v, Thin (M ∘ f) (Icc A C) v)
    (o : WholeBefore (M ∘ f) (Omit P b d) (Omit Q b d)) :
    DoubleSite (M ∘ f) A C P Q b d :=
  ⟨h.cut,h.cut',h.ne,h.tk.mapped M,t,h.cp,h.cq,h.both,h.both',h.p,h.q,h.meet,h.cover,o⟩

theorem DoubleSite.different (h : DoubleSite f A C P Q b d) (n : (f b).2 ≠ (f d).2) :
    CloseRanks f P Q :=
  h.junction.repair h.swap.junction n

theorem CloseRanks.unturn (h : CloseRanks (-f) Q P) : CloseRanks f P Q := by
  intro δ pos
  obtain ⟨M,a,s,o⟩ := h δ pos
  have r : PL.Made turn := (PL.linear (ContinuousLinearEquiv.neg ℝ (M := Strip))).made
  refine ⟨(turn.trans M).trans turn,(r.trans a).trans r,?_,reverse_order o⟩
  intro x
  change dist (-M (-x)) x < δ
  rw [← dist_neg_neg,neg_neg]
  exact s _

theorem CloseRanks.seq
    (h : ∀ ε > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M ε ∧
      CloseRanks (M ∘ f) P Q) : CloseRanks f P Q := by
  intro δ pos
  obtain ⟨M,a,s,w⟩ := h _ (half_pos pos)
  obtain ⟨N,c,t,g⟩ := w _ (half_pos pos)
  exact ⟨M.trans N,a.trans c,small_pair s t,g⟩

end
end Tame.Tip

end
