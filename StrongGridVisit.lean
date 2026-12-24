module

public import StrongGrid
public import StrongBarrierJoint
public import StrongChartsDef

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split
noncomputable section
variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K}

theorem strong_grid_visit (series : Series T R)
    (s : Finset ℕ) {m : ℕ} (hm : m ∈ s)
    (adj : FixedCharts T R)
    {Z : Set FourPoints} (patch : (R m).Removed Z) :
    ∃ P ∈ Support.planes K, ∃ C ⊆ InSection K P, IsConnected C ∧
      (∀ n ∈ s, (C ∩ (R n).winners).Nonempty) ∧
      (C ∩ ((R m).B \ Z)).Nonempty := by
  let i : s := ⟨m,hm⟩
  obtain ⟨D,f,lo,H,budget,hT,charts,eqs,ctrl,response⟩ := adj s ⟨m,hm⟩
  obtain ⟨G,t,cg,lg,ht,levels,cover⟩ := strong_grid D f eqs i hT ctrl
  have chart (n : s) : Nonempty (ConeTest.Chart (D.vary f (G (t n))) (R n)) := by
    rw [levels]
    exact charts n
  obtain ⟨P,p,C,inc,conn,hits,out⟩ :=
    D.barrier_targets f cg (response G cg lg) (fun n : s => R n)
      t ht chart i patch (budget m) (series.marked m).covered cover
  refine ⟨P,p,C,inc,conn,?_,out⟩
  exact fun n hn => hits ⟨n,hn⟩

end
end Tame.Ray.Box

end
