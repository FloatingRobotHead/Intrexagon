module

public import Intrexagon.TraceGroups

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def UniformAt (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop) (u : Z) :=
  ∀ s ∈ visits f I u, ∀ t ∈ visits f I u,
    (∀ᶠ w : ℝ × ℝ in 𝓝[I ×ˢ I] (s,t), ¬ R w.1 w.2) ∨
    ∃ J m, 0 ≤ m ∧ ∀ᶠ w : ℝ × ℝ in 𝓝[I ×ˢ I] (s,t),
      R w.1 w.2 ∧ Missing f J m w.1 w.2

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {O T : Set Z}
  {s t δ : ℝ} {u : Z} {x : Strip}
variable {A B A' B' : Set ℝ}

theorem Regime.mono (a : Regime f R A B) (s : A' ⊆ A) (t : B' ⊆ B)
    {g : ℝ → Strip} (l : EqOn g f A') (r : EqOn g f B') :
    Regime g R A' B' := by
  rcases a with h|⟨J,m,p,k⟩
  · exact Or.inl (fun _ x _ y => h _ (s x) _ (t y))
  refine Or.inr ⟨J,m,p,fun i x j y => ?_⟩
  unfold Missing
  rw [l x,r y]
  exact k _ (s x) _ (t y)

theorem UniformAt.cover (a : UniformAt f I R u) (k : IsCompact I) (c : ContinuousOn f I) :
    ∃ δ > 0, ∀ s ∈ visits f I u, ∀ t ∈ visits f I u,
      Regime f R (I ∩ ball s δ) (I ∩ ball t δ) := by
  let H := visits f I u
  let W : Set (Set (ℝ × ℝ)) := {V | IsOpen V ∧
    ((∀ w ∈ V ∩ I ×ˢ I, ¬ R w.1 w.2) ∨
    ∃ J m, 0 ≤ m ∧ ∀ w ∈ V ∩ I ×ˢ I, R w.1 w.2 ∧ Missing f J m w.1 w.2)}
  have cov : H ×ˢ H ⊆ ⋃₀ W := by
    rintro ⟨s,t⟩ ⟨x,y⟩
    rcases a s x t y with h|⟨J,m,p,h⟩
    · obtain ⟨V,z,o,e⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
      exact ⟨V,⟨o,Or.inl fun _ w => z w.1 w.2⟩,e⟩
    obtain ⟨V,z,o,e⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    exact ⟨V,⟨o,Or.inr ⟨J,m,p,fun _ w => z w.1 w.2⟩⟩,e⟩
  have cp := visits_compact k c u
  obtain ⟨δ,p,q⟩ := lebesgue_number_lemma_of_metric_sUnion (c := W) (cp.prod cp)
    (fun _ z => z.1) cov
  refine ⟨δ,p,?_⟩
  intro s x t y
  obtain ⟨V,⟨_,b⟩,z⟩ := q (s,t) ⟨x,y⟩
  have mem (i) (a : i ∈ I ∩ ball s δ) (j) (b : j ∈ I ∩ ball t δ) :
      (i,j) ∈ V ∩ I ×ˢ I := by
    refine ⟨z ?_,a.1,b.1⟩
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨a.2,b.2⟩
  rcases b with b|⟨J,m,r,h⟩
  · exact Or.inl (fun _ i _ j => b _ (mem _ i _ j))
  exact Or.inr ⟨J,m,r,fun _ i _ j => h _ (mem _ i _ j)⟩

theorem UniformAt.seeded (a : UniformAt f (Icc s t) R u) (l : s < t)
    (cf : ContinuousOn f (Icc s t)) {g : ℝ → Strip} (c : ContinuousOn g (Icc s t))
    (j : InjOn g (Icc s t)) (q : Thin g (Icc s t) u) (closed : IsClosed F)
    (fr : Free g (Icc s t) F u) (sub : visits g (Icc s t) u ⊆ visits f (Icc s t) u)
    (same : ∀ x ∈ visits g (Icc s t) u, g =ᶠ[𝓝[Icc s t] x] f)
    (H : Set ℝ → Prop) (local0 : ∀ x ∈ visits f (Icc s t) u,
      ∃ V ∈ 𝓝[Icc s t] x, ∀ A ⊆ V, H A) :
    ∃ ι : Type, Finite ι ∧ ∃ (A : ι → Set ℝ) (h : Profile ι) (ρ : ℝ), 0 < ρ ∧
      Stage g (Icc s t) R F (ball u ρ) A h ∧ (∀ i, H (A i)) ∧
      (∀ i, EqOn g f (A i)) ∧ ∀ i, ∃ x ∈ visits f (Icc s t) u, A i ∈ 𝓝[Icc s t] x := by
  obtain ⟨δ,p,z⟩ := a.cover isCompact_Icc cf
  let I := Icc s t
  let X := visits g I u
  have k := visits_compact isCompact_Icc c u
  have room (x : X) : ∃ O, IsOpen O ∧ x.val ∈ O ∧
      ∀ A ⊆ I ∩ O, H A ∧ EqOn g f A := by
    obtain ⟨V,v,h⟩ := local0 x (sub x.property)
    obtain ⟨O,e,o,m⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((eventually_mem_set.mpr v).and (same x x.property)))
    exact ⟨O,o,m,fun A w => ⟨h _ (fun _ t => (e (w t).2 (w t).1).1),
      fun _ t => (e (w t).2 (w t).1).2⟩⟩
  choose O o m ok using room
  let V (x : X) := ball x.val δ ∩ O x
  have vo (x) : IsOpen (V x) := isOpen_ball.inter (o x)
  obtain ⟨ι,fin,B,v,h,d,b⟩ := pieces (U := V) k (visits_sparse q)
    vo (fun x m0 => ⟨⟨x,m0⟩,mem_ball_self p,m _⟩)
  have member (i) := sub (v i).property
  have sub (i) := (h i).2.2.1
  have cp (i) := (h i).1
  obtain ⟨y,T,w,safe,e⟩ := free_profile c j closed fr cp sub d
  obtain ⟨ρ,o,m,A,u0,n,r,t0⟩ := seeded_disk (V := fun i => V (v i)) l c q
    cp (fun i => (h i).2.1) sub b e (fun i => vo (v i)) (fun i => (h i).2.2.2) w
  have near (i) : A i ⊆ Icc s t ∩ ball (v i).val δ :=
    fun _ m => ⟨(u0 i m).1,(u0 i m).2.1⟩
  have good (i) := ok (v i) (A i) (fun _ a => ⟨(u0 i a).1,(u0 i a).2.2⟩)
  have eq (i) := (good i).2
  refine ⟨ι,fin,A,y,ρ,o,⟨r,?_,fun i => (u0 i).trans inter_subset_left,t0,
    fun _ z a => safe _ z (m a)⟩,fun i => (good i).1,eq,?_⟩
  · exact fun i j => (z _ (member i) _ (member j)).mono (near i) (near j) (eq i) (eq j)
  intro i
  obtain ⟨x,m,w⟩ := n i
  exact ⟨x,⟨m.1,by rw [← eq i (mem_of_mem_nhdsWithin m.1 w)]; exact m.2⟩, w⟩

end
end Tame.Clear

end
