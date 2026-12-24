module
public import FiniteCells

@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section

structure PlaneTest extends AffineTest R3 where
  ne : L ≠ 0

namespace PlaneTest
theorem dense (p : PlaneTest) : Dense {x : R3 | p.eval x ≠ 0} := by
  have op := p.L.isOpenMap_of_finiteDimensional (LinearMap.surjective_iff_ne_zero.mpr p.ne)
  exact ((dense_compl_singleton p.c).preimage op).mono fun _ h => sub_ne_zero.mpr h

theorem avoid {S : Set PlaneTest} (h : S.Finite) :
    Dense {x : R3 | ∀ p ∈ S, p.eval x ≠ 0} := by
  have all := dense_biInter_of_isOpen (f := fun p : PlaneTest => {x : R3 | p.eval x ≠ 0})
    (fun p _ => isOpen_ne_fun (f := p.eval) p.eval_cont (continuous_const (y := 0))) h.countable (fun p _ => p.dense)
  exact all.mono fun _ m => mem_iInter₂.mp m

end PlaneTest
end
end WeakSakuma
end
