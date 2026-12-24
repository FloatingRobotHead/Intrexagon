module

public import Intrexagon.HalfRead

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

structure OrdinaryContact (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip)
    (D : Set ℝ) (i j : ℝ) : Prop where
  aligned : Bond J K p j i
  off : ordinate J K p i ≠ 0
  weak : ¬ OrdinaryFull J K p j i
  high : SameView J K p f D i
  low : SameView J K p f D j

def Traced (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (D P Q : Set ℝ) :=
  ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
    OrdinaryContact J K p f D i j

def PairCone (f : ℝ → Strip) (D : Set ℝ) (i j : ℝ) :=
  ∃ (a b : ℚ) (n : ℕ), (b:ℝ) ≠ 0 ∧
    ∀ᶠ w : ℝ × ℝ in 𝓝[D ×ˢ D] (j,i),
      (Graph.shear a b (f w.1).2).2 - (Graph.shear a b (f w.2).2).2 ≤
        (n:ℝ) * |(Graph.shear a b (f w.1).2).1 - (Graph.shear a b (f w.2).2).1|

def ErrorFootprint (f : ℝ → Strip) (P Q : Set ℝ) :=
  (fun i => (f i).2) '' conflicts f P Q

structure WeakErrors (f : ℝ → Strip) (D P Q : Set ℝ) : Prop where
  small : Graph.Thin (ErrorFootprint f P Q)
  cones : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 → PairCone f D i j
  off : ∀ z ∈ ErrorFootprint f P Q, z.2 ≠ 0

variable {A b C e p L t R δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Camera} {K : Knot} {M : Strip ≃ₜ Strip}

theorem OrdinaryContact.cone (h : OrdinaryContact J K p f D i j) : PairCone f D i j := by
  obtain ⟨a,b,n,nz,u⟩ := Graph.rational_test h.aligned.low h.aligned.high h.aligned.same h.weak
  refine ⟨a,b,n,nz,?_⟩
  have eq : ∀ᶠ w : ℝ × ℝ in 𝓝[D ×ˢ D] (j,i),
      (f w.1).2 = proj J K p w.1 ∧ (f w.2).2 = proj J K p w.2 := by
    rw [nhdsWithin_prod_eq]
    exact Filter.Eventually.prod_mk h.low h.high
  filter_upwards [u.filter_mono nhdsWithin_le_nhds,eq] with w l t
  unfold Graph.ConeBound at l
  rwa [t.1,t.2,← Graph.proj_look,← Graph.proj_look]

theorem Traced.errors (h : Traced J K p f D P Q) (tk : Pieces f D P Q)
    (dust : Graph.SparsePlane J K p) : WeakErrors f D P Q := by
  have inc : ErrorFootprint f P Q ⊆ Graph.weak J K p (Graph.ordinary J K p) := by
    rintro _ ⟨i,⟨mi,j,mj,lt,e⟩,rfl⟩
    have q := h _ mi _ mj lt e
    exact ⟨j,q.aligned.on.trans_ne q.off,i,q.aligned,q.weak,(q.low.here (tk.last mj)).symm.trans e.symm⟩
  obtain ⟨H,c,s⟩ := dust
  refine ⟨⟨H,c,inc.trans s⟩,fun _ a _ b l u => (h _ a _ b l u).cone,?_⟩
  intro z hz
  obtain ⟨j,m,_,_,_,rfl⟩ := inc hz
  exact m

theorem SignedCut.trace (h : SignedCut J K p .plane A b C P Q f F)
    (r : Target J K p L t R) (v : Survey J K p t .plane) (la : L ≤ A) (cr : C ≤ R)
    (a : HalfRead J K p f (Icc A C)) (tk : Pieces f (Icc A C) P Q)
    (g : Cleared M f (Icc A C) P Q {y | Signed .plane y} F δ)
    (z : Protects J K p .plane P Q M f) : Traced J K p (M ∘ f) (Icc A C) P Q := by
  intro i mi j mj lt e
  obtain ⟨ei,ej,ns⟩ := g.remains _ mi _ mj lt e
  simp only [Function.comp_apply,ei,ej] at lt e
  have hi := tk.first mi
  have hj := tk.last mj
  obtain ⟨w,ne⟩ := a.see i hi j hj lt e (fun y => ns (Or.inl y))
  have n : ¬ Signed .plane (ordinate J K p i) := fun s => ne (signed_plane s)
  obtain ⟨m1,m2⟩ := z _ mi _ mj w n
  exact ⟨w,ne,h.source.weak r v la cr mi mj w n,(a.real i hi ne).map (tk.cont i hi) m1,
    (a.real j hj (w.on.trans_ne ne)).map (tk.cont j hj) m2⟩

end
end Tame.Level

end
