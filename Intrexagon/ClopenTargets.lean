module

public import Intrexagon.LowerRoom
public import Intrexagon.Inward

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {D : Set Z} {s t : ℝ}
  {u : Z} {x : Strip}
variable {B X : Set ℝ} {ι : Type} {W : ι → Set ℝ}

theorem refine_open (c : IsCompact X) (q : IsTotallyDisconnected X) (m : B ⊆ X)
    {U : B → Set ℝ} (o : ∀ x, IsOpen (U x)) (v : ∀ x : B, x.val ∈ U x) :
    ∃ ι : Type, Countable ι ∧ ∃ (W : ι → Set ℝ) (p : ι → B), PiecesOn B X W ∧
      ∀ i, W i ⊆ U (p i) := by
  let _ := totallyDisconnectedSpace_subtype_iff.mpr q
  apply groups c m U o
  intro x hx
  exact ⟨⟨x,hx⟩,by rw [connectedComponent_eq_singleton,singleton_subset_iff]; exact v _⟩

theorem PiecesOn.rooms [Countable ι] (a : PiecesOn B (visits f I u) W)
    (c : ContinuousOn f I) (j : InjOn f I) (cf : IsClosed F) (free : Free f I F u) :
    ∃ V : ι → Set ℝ, Pairwise (fun i k => Disjoint (V i) (V k)) ∧
      ∀ i, IsOpen (V i) ∧ (∀ s ∈ W i, (f s).1 ∈ V i) ∧
        (∀ s ∈ visits f I u, (f s).1 ∈ closure (V i) → s ∈ W i) ∧
        ∀ᶠ x in 𝓝 u, ∀ z ∈ V i, (z,x) ∉ F := by
  let H := fun s => (f s).1
  let L i := H '' W i
  let R i := H '' (visits f I u \ W i)
  have k (i) : IsCompact (L i) :=
    (a.comp i).image_of_continuousOn (c.fst.mono (fun _ m => (a.sub i m).1))
  have g (i) : IsCompact (R i) :=
    (a.comp' i).image_of_continuousOn (c.fst.mono (fun _ m => m.1.1))
  have clear (i) : L i ×ˢ {u} ⊆ Fᶜ := by
    rintro ⟨_,x⟩ ⟨⟨s,h,rfl⟩,m⟩
    have e := a.sub i h
    exact (show f s = (H s,x) from Prod.ext rfl (e.2.trans (show x = u from m).symm)) ▸ free _ e
  choose V D op d v b x using fun i =>
    generalized_tube_lemma (k i) isCompact_singleton cf.isOpen_compl (clear i)
  have sub (i) : L i ⊆ V i ∩ (R i)ᶜ := by
    refine fun _ h => ⟨v i h,?_⟩
    rintro ⟨t,⟨m,n⟩,y⟩
    obtain ⟨s,z,rfl⟩ := h
    have e := a.sub i z
    exact n ((j m.1 e.1 (Prod.ext y (m.2.trans e.2.symm))).symm ▸ z)
  have sep (i k) (n : i ≠ k) : Disjoint (L i) (V k ∩ (R k)ᶜ) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,m,rfl⟩ y
    exact y.2 ⟨s,⟨a.sub i m,disjoint_left.mp (a.dis n) m⟩,rfl⟩
  obtain ⟨U,y,l⟩ := open_parts (fun i => (k i).isClosed)
    (fun i => (op i).inter (g i).isClosed.isOpen_compl) sub sep
  refine ⟨U,l,fun i => ⟨(y i).1,fun _ m => (y i).2.1 (mem_image_of_mem _ m),?_,?_⟩⟩
  · intro s m e
    exact by_contra fun z => ((y i).2.2 e).2 ⟨s,⟨m,z⟩,rfl⟩
  filter_upwards [(d i).mem_nhds (b i (mem_singleton u))] with q h z m
  exact x i (show (z,q) ∈ V i ×ˢ D i from ⟨((y i).2.2 (subset_closure m)).1,h⟩)

structure WindowAt (f : ℝ → Strip) (I L W : Set ℝ) (u : Z) (V : Set ℝ)
    (p : ℝ → ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  cont : Continuous p
  bound : ∀ x, p x ∈ Icc (0:ℝ) 1
  off : ∀ z ∉ V, p z = 0
  marked : ∀ s ∈ W, (f s).1 ∈ V
  band : ∀ s ∈ I, (f s).2 ∈ ball u ρ → (f s).1 ∈ closure V →
    s ∈ L ∧ (f s).1 ∈ V ∧ ∀ᶠ t in 𝓝[I] s, p (f t).1 = 1

theorem durable {H : ℝ → Prop} (m : ∀ᶠ t in 𝓝[I] s, H t) :
    ∀ᶠ x in 𝓝 s, ∀ᶠ t in 𝓝[I] x, H t :=
  (eventually_nhdsWithin_iff.mp m).eventually_nhds.mono fun _ h => eventually_nhdsWithin_iff.mpr h

theorem band_window {V L A : Set ℝ} (c : ContinuousOn f I) (k : IsCompact I)
    (b : IsCompact A) (h : A ⊆ visits f I u) (l : ∀ s ∈ A, L ∈ 𝓝[I] s)
    (op : IsOpen V) (v : ∀ s ∈ A, (f s).1 ∈ V)
    (y : ∀ s ∈ visits f I u, (f s).1 ∈ closure V → s ∈ A) :
    ∃ p ρ, WindowAt f I L A u V p ρ := by
  let H := (fun s => (f s).1) '' A
  have cl : IsClosed H := (b.image_of_continuousOn (c.fst.mono (fun _ w => (h w).1))).isClosed
  have d : H ⊆ V := image_subset_iff.mpr fun _ z => v _ z
  obtain ⟨p,r,w,e,g⟩ := plateau cl op d
  let P s := (f s).1 ∈ closure V → s ∈ L ∧ (f s).1 ∈ V ∧ ∀ᶠ t in 𝓝[I] s, p (f t).1 = 1
  have near (s) (m : s ∈ I) (x : (f s).2 = u) : ∀ᶠ j in 𝓝[I] s, P j := by
    by_cases a : (f s).1 ∈ closure V
    · have ms := y s ⟨m,x⟩ a
      have sp : ∀ᶠ t in 𝓝[I] s, p (f t).1 = 1 := (c.fst s m).eventually (g _ (mem_image_of_mem _ ms))
      filter_upwards [l s ms,(c.fst s m).eventually (op.mem_nhds (v _ ms)),
        (durable sp).filter_mono nhdsWithin_le_nhds] with t a b z using fun _ => ⟨a,b,z⟩
    filter_upwards [(c.fst s m).eventually (isClosed_closure.isOpen_compl.mem_nhds a)] with t h using
      fun z => (h z).elim
  obtain ⟨ρ,z,j⟩ := Tip.localize k c.snd near
  exact ⟨p,ρ,z,r,w,e,v,fun _ n y => j _ n y⟩

end
end Tame.Clear

end
