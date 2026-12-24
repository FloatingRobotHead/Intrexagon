module

public import Intrexagon.FiniteHoles

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level

def frame (a b : ℝ) (n : b ≠ 0) : Z ≃ₜ Z where
  toFun := Graph.shear a b
  invFun := Graph.unshear a b
  left_inv := Graph.undo a n
  right_inv := by
    intro z
    ext <;> simp [Graph.shear,Graph.unshear] <;> field_simp
    ring
  continuous_toFun := Graph.cont_shear _ _
  continuous_invFun := by unfold Graph.unshear; fun_prop

def adverse (f : ℝ → Strip) (P Q : Set ℝ) (s t : ℝ) :=
  s ∈ Q ∧ t ∈ P ∧ (f s).1 < (f t).1

def StableRank (f : ℝ → Strip) (I P : Set ℝ) (u : Z) :=
  ∀ s ∈ visits f I u, ∀ᶠ t in 𝓝[I] s, t ∈ P ↔ s ∈ P

variable {f : ℝ → Strip} {I P Q : Set ℝ} {F : Set Strip} {X : Set Z} {u : Z}
  {s t i j b e δ : ℝ} {M : Strip ≃ₜ Strip}

theorem adverse_bad (a : Pieces f I P Q) : bad f I (adverse f P Q) = ErrorFootprint f P Q := by
  ext x
  constructor
  · rintro ⟨s,_,t,_,⟨y,z,l⟩,p,q⟩
    exact ⟨t,⟨z,s,y,l,q.trans p.symm⟩,q⟩
  rintro ⟨t,⟨z,s,y,l,g⟩,q⟩
  exact ⟨s,a.last y,t,a.first z,⟨y,z,l⟩,g.symm.trans q,q⟩

def Framed (f : ℝ → Strip) (I : Set ℝ) (i j : ℝ) :=
  ∃ (J : Z ≃ₜ Z) (m : ℝ), 0 ≤ m ∧ ∀ᶠ w : ℝ × ℝ in 𝓝[I ×ˢ I] (j,i),
    Missing f J m w.1 w.2

structure FramedErrors (f : ℝ → Strip) (I P Q : Set ℝ) : Prop where
  small : Graph.Thin (ErrorFootprint f P Q)
  cones : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 → Framed f I i j
  off : ∀ z ∈ ErrorFootprint f P Q, z.2 ≠ 0

theorem _root_.Tame.Level.PairCone.framed (h : PairCone f I i j) : Framed f I i j := by
  obtain ⟨a,b,n,hb,k⟩ := h
  exact ⟨frame a b hb,n,Nat.cast_nonneg _,k⟩

theorem _root_.Tame.Level.WeakErrors.framed (g : WeakErrors f I P Q) : FramedErrors f I P Q :=
  ⟨g.small,fun _ m _ n l e => (g.cones _ m _ n l e).framed,g.off⟩

theorem local_uniform (a : Pieces f I P Q) (d : Disjoint P Q)
    (z : StableRank f I P u) (v : StableRank f I Q u)
    (k : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 → (f j).2 = u → Framed f I i j) :
    UniformAt f I (adverse f P Q) u := by
  intro s m t n
  have q : ∀ᶠ w : ℝ × ℝ in 𝓝[I ×ˢ I] (s,t),
      (w.1 ∈ Q ↔ s ∈ Q) ∧ (w.2 ∈ P ↔ t ∈ P) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.Eventually.prod_mk (v s m) (z t n)
  by_cases y : s ∈ Q ∧ t ∈ P
  · have eq := n.2.trans m.2.symm
    have ne : (f t).1 ≠ (f s).1 := by
      intro h
      exact disjoint_left.mp d y.2 ((a.inj n.1 m.1 (Prod.ext h eq)).symm ▸ y.1)
    have ct := (a.cont.fst.prodMap a.cont.fst) (s,t) (show (s,t) ∈ I ×ˢ I from ⟨m.1,n.1⟩)
    rcases ne.lt_or_gt with l|l
    · left
      have hold := ct.snd.eventually_lt ct.fst l
      exact hold.mono fun _ h r => h.not_gt r.2.2
    obtain ⟨J,r,p,g⟩ := k t y.2 s y.1 l eq m.2
    refine Or.inr ⟨J,r,p,?_⟩
    filter_upwards [q,g,ct.fst.eventually_lt ct.snd l] with w e b z using
      ⟨⟨e.1.mpr y.1,e.2.mpr y.2,z⟩,b⟩
  exact Or.inl (q.mono fun _ g r => y ⟨g.1.mp r.1,g.2.mp r.2.1⟩)

theorem weak_uniform (a : Pieces f I P Q) (d : Disjoint P Q)
    (z : StableRank f I P u) (v : StableRank f I Q u)
    (k : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 → PairCone f I i j) :
    UniformAt f I (adverse f P Q) u := by
  apply local_uniform a d z v
  exact fun _ x _ y t e _ => (k _ x _ y t e).framed

theorem FramedErrors.clear_away (w : FramedErrors f (Icc s t) P Q)
    (l : s < t) (a : Pieces f (Icc s t) P Q) (d : Disjoint P Q)
    (q : ∀ v, Thin f (Icc s t) v) (cf : IsClosed F)
    (x : X.Finite) (dis : Disjoint (ErrorFootprint f P Q) X)
    (stable : ∀ u ∉ X, StableRank f (Icc s t) P u ∧ StableRank f (Icc s t) Q u)
    (fr : ∀ v ∈ ErrorFootprint f P Q, Free f (Icc s t) F v) : OpenMotion f s t P Q F := by
  have sp := w.small
  rw [← adverse_bad a] at fr sp
  intro δ p
  obtain ⟨D,_,M,r,b⟩ := away l a.cont a.inj q cf sp x
    (fun u y => local_uniform a d (stable u y).1 (stable u y).2
      (fun _ i _ j l e _ => w.cones _ i _ j l e)) (fun _ m _ => fr _ m) p
  refine ⟨M,r.approx,b,r.fixed,?_,r.thin q ordConnected_Icc⟩
  intro i m j n e
  by_contra! k
  simp only [Function.comp_apply,r.height] at k
  obtain ⟨y,v,z⟩ := r.remaining _ (a.last n) _ (a.first m) ⟨n,m,k⟩ e.symm
  simp only [Function.comp_apply,y,v] at e
  have err : (f j).2 ∈ ErrorFootprint f P Q := ⟨i,⟨m,j,n,k,e⟩,e⟩
  apply z
  rw [adverse_bad a]
  exact ⟨subset_closure err,disjoint_left.mp dis err⟩

end
end Tame.Clear

end
