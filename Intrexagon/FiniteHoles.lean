module

public import Intrexagon.PatchUnion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {D : Set Z} {s t δ : ℝ}
  {u : Z} {x : Strip} {M : Strip ≃ₜ Strip}
variable {X : Set Z}

theorem compact_bad (k : IsCompact I) (c : ContinuousOn f I) (R : ℝ → ℝ → Prop) :
    IsCompact (closure (bad f I R)) := by
  have h : IsCompact (Tip.shadow f I) := k.image_of_continuousOn c.snd
  apply h.of_isClosed_subset isClosed_closure
  exact closure_minimal (by rintro x ⟨s,m,t,n,r,e,l⟩; exact ⟨s,m,e⟩) h.isClosed

theorem UniformAt.closed (a : UniformAt f I R u) (k : IsCompact I) (c : ContinuousOn f I)
    (m : u ∈ closure (bad f I R)) : u ∈ bad f I R := by
  let A := {w ∈ I ×ˢ I | R w.1 w.2}
  let Y := Prod.map (fun s => (f s).2) (fun t => (f t).2)
  have sub : closure A ⊆ I ×ˢ I := closure_minimal (fun _ b => b.1) (k.prod k).isClosed
  have z := ((k.prod k).of_isClosed_subset isClosed_closure sub).image_of_continuousOn
    ((c.snd.prodMap c.snd).mono sub)
  have d : MapsTo Function.diag (bad f I R) (Y '' closure A) := by
    rintro x ⟨s,h,t,g,r,e,b⟩
    exact ⟨(s,t),subset_closure ⟨⟨h,g⟩,r⟩,Prod.ext e b⟩
  have y := d.closure continuous_diag m
  rw [show closure (Y '' closure A) = _ from z.isClosed.closure_eq] at y
  obtain ⟨⟨s,t⟩,l,w⟩ := y
  have es : (f s).2 = u := congrArg Prod.fst w
  have et : (f t).2 = u := congrArg Prod.snd w
  have i := sub l
  refine ⟨s,i.1,t,i.2,?_,es,et⟩
  rcases a s ⟨i.1,es⟩ t ⟨i.2,et⟩ with v|⟨_,_,_,v⟩
  · obtain ⟨x,q,r⟩ := mem_closure_iff_nhds.mp l _ (eventually_nhdsWithin_iff.mp v)
    exact (q r.1 r.2).elim
  exact (v.self_of_nhdsWithin i).1

theorem thin_closure (k : IsCompact I) (c : ContinuousOn f I) (q : Graph.Thin (bad f I R))
    (fin : X.Finite) (h : ∀ u ∉ X, UniformAt f I R u) :
    IsTotallyDisconnected (closure (bad f I R)) := by
  have sub : closure (bad f I R) ⊆ X ∪ bad f I R := by
    intro u m
    by_cases z : u ∈ X
    · exact Or.inl z
    exact Or.inr ((h u z).closed k c m)
  intro D d e
  by_cases z : D ⊆ X
  · exact fin.countable.isTotallyDisconnected D z e
  obtain ⟨u,m,v⟩ := not_subset.mp z
  exact q.isolated fin.isClosed e (d.trans sub) m v

theorem away (l : s < t) (c : ContinuousOn f (Icc s t)) (j : InjOn f (Icc s t))
    (q : ∀ v, Thin f (Icc s t) v) (cf : IsClosed F) (e : Graph.Thin (bad f (Icc s t) R))
    (fin : X.Finite) (a : ∀ v ∉ X, UniformAt f (Icc s t) R v)
    (z : ∀ v ∈ bad f (Icc s t) R, v ∉ X → Free f (Icc s t) F v)
    (d : 0 < δ) :
    ∃ D ⊆ Xᶜ, ∃ M, Sweep f (Icc s t) R F D (closure (bad f (Icc s t) R) ∩ Xᶜ) M ∧
      Stack.Small M δ :=
  global_sweep l c j q cf e (compact_bad isCompact_Icc c R)
    (thin_closure isCompact_Icc c e fin a) fin.isClosed.isOpen_compl
    (fun v m => ⟨a v m.2,z v ((a v m.2).closed isCompact_Icc c m.1) m.2⟩) d

end
end Tame.Clear

end
