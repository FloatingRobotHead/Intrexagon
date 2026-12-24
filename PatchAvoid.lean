module
public import LocalCrossing
public import CappedCircles
public import BandOpen

@[expose] public section
namespace WeakSakuma
open Set Function Topology

theorem CappedPair.clear_axes {X : Type} [TopologicalSpace X] [T2Space X]
    {f : StandardDisk → X} {γ η : T → StandardDisk} {U : Set X}
    (P : CappedPair f U γ η) (c : Continuous f) (two : AtMostTwo f)
    {J : T × I × I → X} (ej : IsEmbedding J)
    {A B : T × I → StandardDisk} (ea : IsEmbedding A) (eb : IsEmbedding B)
    (ca : ∀ s, A (s,halfLevel) = γ s) (cb : ∀ s, B (s,halfLevel) = η s)
    (hor : ∀ s u, J (s,u,halfLevel) = f (A (s,u)))
    (vert : ∀ s v, J (s,halfLevel,v) = f (B (s,v))) :
    ∃ V : Set X, IsOpen V ∧ range (f ∘ γ) ⊆ V ∧
      ∀ s u v, J (s,u,v) ∈ V → J (s,u,v) ∈ range f → u = halfLevel ∨ v = halfLevel := by
  let D := {p : T × I | 0 < p.2 ∧ p.2 < 1}
  let Z := A '' D ∪ B '' D
  have op : IsOpen Z := (band_open ea).union (band_open eb)
  have closed : IsClosed (f '' Zᶜ) := (op.isClosed_compl.isCompact.image c).isClosed
  refine ⟨(f '' Zᶜ)ᶜ,closed.isOpen_compl,?_,?_⟩
  · rintro _ ⟨s,rfl⟩ ⟨z,hz,eq⟩
    have mid : (s,halfLevel) ∈ D := by
      change (0 : ℝ) < 1/2 ∧ (1 : ℝ)/2 < 1
      norm_num
    have ne : γ s ≠ η s := fun e => disjoint_left.mp P.dis (mem_range_self s) ⟨s,e.symm⟩
    apply hz
    by_cases a : γ s = z
    · exact Or.inl ⟨_,mid,(ca s).trans a⟩
    have b := two _ _ _ ne a (P.agree s).symm eq.symm
    exact Or.inr ⟨_,mid,(cb s).trans b⟩
  · rintro s u v h ⟨z,eq⟩
    have hz : z ∈ Z := by_contra fun bad => h ⟨z,bad,eq⟩
    rcases hz with ⟨⟨t,w⟩,_,rfl⟩ | ⟨⟨t,w⟩,_,rfl⟩
    · exact Or.inr (congrArg (fun x => x.2.2) (ej.injective (eq.symm.trans (hor t w).symm)))
    exact Or.inl (congrArg (fun x => x.2.1) (ej.injective (eq.symm.trans (vert t w).symm)))

end WeakSakuma
end
