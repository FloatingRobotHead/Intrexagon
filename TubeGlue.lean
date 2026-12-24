module

public import TubeParam

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tubular
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section

variable {n : ℕ} [NeZero n]

def label (n : ℕ) [NeZero n] (t : T) : Fin n × EdgeTime :=
  Classical.choose (show ∃ q : Fin n × EdgeTime, station q.1 q.2 = t by
    obtain ⟨i,s,e⟩ := station_surj (n:=n) t
    exact ⟨(i,s),e⟩)

theorem label_eq (i : Fin n) (s : EdgeTime) : label n (station i s) = (i,s) := by
  unfold label
  generalize_proofs H
  have h := station_unique (Classical.choose_spec H)
  exact Prod.ext h.1 h.2

end
end Tame.Tubular

end
