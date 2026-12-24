module
public import RefineCollar

@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {a : T → X} {U : Set X} {q : X → R3}

def LooseDisk (q : X → R3) (A U : Set X) : Prop :=
  ∃ d : Plane → X, ContinuousOn d slab ∧ InjOn d slab ∧ Tame.Poly.Form slab (q ∘ d) ∧
    range (d ∘ rim) = A ∧ (∀ x, ‖x‖ < 1 → d x ∈ U)

theorem match_square_rim {d : Plane → X} (cd : ContinuousOn d slab) (id' : InjOn d slab)
    (ha : IsEmbedding a) (same : range (d ∘ rim) = range a) :
    ∃ k : Plane → Plane, ContinuousOn k (range rim) ∧ InjOn k (range rim) ∧
      MapsTo k (range rim) (range rim) ∧ ∀ s, d (k (rim s)) = a s := by
  have ha' : IsEmbedding (d ∘ rim) :=
    ((cd.comp_continuous rim_cont (fun s => (rim_norm s).le)).isClosedEmbedding
      (fun s t h => rim_inj (id' (rim_norm s).le (rim_norm t).le h))).isEmbedding
  obtain ⟨e,h⟩ := trace_matching ha ha' same.symm
  have em := (rim_cont.isClosedEmbedding rim_inj).isEmbedding
  let r := em.toHomeomorph
  let k (x : Plane) := if hx : x ∈ range rim then rim (e (r.symm ⟨x,hx⟩)) else 0
  have eq (s) : k (rim s) = rim (e s) := by
    rw [show k (rim s) = rim (e (r.symm (r s))) from by simp only [k,dif_pos (mem_range_self s)]; rfl,r.symm_apply_apply]
  refine ⟨k,continuousOn_iff_continuous_restrict.mpr ?_,?_,?_,fun s => by rw [eq]; exact h s⟩
  · apply (rim_cont.comp (e.continuous.comp r.symm.continuous)).congr
    intro x
    change rim (e (r.symm x)) = k x.val
    simp only [k,dif_pos x.property]
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ p
    simp only [eq] at p
    exact congrArg rim (e.injective (rim_inj p))
  · rintro _ ⟨s,rfl⟩
    rw [eq]
    exact mem_range_self _

end
end WeakSakuma
end
