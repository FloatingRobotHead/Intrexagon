module
public import StarSkeleton

@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {X V I : Type}

theorem CoversExact.reindex {U : V → Set X} (h : CoversExact U) (e : I ≃ V) :
    CoversExact (U ∘ e) := by
  intro k diag cycle
  let f := fun i j => k (e.symm i) (e.symm j)
  have cf (i j l : V) (meet : (U i ∩ U j ∩ U l).Nonempty) :
      f i j + f j l = f i l :=
    cycle (e.symm i) (e.symm j) (e.symm l) (by simpa using meet)
  obtain ⟨b,hb⟩ := h f (fun i => diag _) cf
  refine ⟨b ∘ e,fun i j meet => ?_⟩
  simpa [f] using hb (e i) (e j) meet

namespace Skeleton.Nerve
variable {S : Skeleton}

theorem exact_of_equiv {U : V → Set X} (e : Fin S.v ≃ V)
    (h : S.Nerve (U ∘ e)) (ex : CoversExact U) : S.AllExact :=
  S.nerve_exact _ h (ex.reindex e)

end Skeleton.Nerve
end
end WeakSakuma.Terminal
end
