module

public import PairTailFinish
public import FlatLimitFinal
public import ApproachDeviation
public import JUnlocked
public import PersistentArc
public import SweepSequence
public import SweepSplice
public import SweepThresholdCoherent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

theorem ScaleArray.same_of_failure (seam : A.Seamed) (splice : A.Spliced)
    (rate : A.Dyadic) (inc : FlatLimit.exclusions K ⊆ L) (no : ¬ Minor.HasCertificate K) :
    A.I = A.J := by
  by_contra ne
  obtain ⟨E,rev,x,y,t,h⟩ := Mixed.persistent_of_distinct A seam no ne
  obtain ⟨d,hd,long⟩ := longitudinal_bound A
  obtain ⟨m,samples,lift,bound⟩ :=
    ((h.samples seam splice no).and ((Mixed.Sweep.rows h).and long)).exists
  choose k p z sample acc using samples
  obtain ⟨v,row⟩ := lift k p z sample
  let Z (n) := reading A rev (p n) (z n)
  have valid (n) : Valid (A.p m) rev d A.margin A.upper (A.μ m n) (Z n) :=
    valid_reading A rev (p n) (z n) (bound _ _ _) (acc n) (sample n).base
      (sample n).station (sample n).before (sample n).after
  apply no
  apply row.finish h.mixed rate
  intro φ mono
  obtain ⟨r,u,c⟩ := row.extract hd mono valid
  by_cases dep : transverse r.W r.Z rev ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)}
  · let s : Limit (A.p m) rev (A.μ m) Z := ⟨φ ∘ r.φ,mono.comp r.mono,r.A,r.W,r.Z,r.a,r.v,r.g,
      r.ca,r.cw,r.cz,r.nonzero,r.order,r.tracks⟩
    obtain ⟨_,l,eq,away,good⟩ := s.flat_line (p := p) (z := z) dep
    obtain ⟨oi,oj⟩ := h.arm.outside t h.interior
    obtain ⟨f,D,X,b⟩ := c.flat_geometry h.mem_endpoints oi oj dep eq (fun a => away (inc a)) good
    obtain ⟨w,g,ep,en,test⟩ := c.flat_bracket_of b
    exact (c.unlocked test (fun n => (sample (φ n)).single) (c.flat_slopes h.mixed no test)).elim
  refine ⟨r,u,c,dep,?_⟩
  filter_upwards [(tendsto_pi_nhds.mp c.cv 0).eventually (c.flat h.mixed no dep)] with i hi
  have line := hi (row.data _).first
  rw [c.a] at line
  rw [← neg_sub]
  exact Submodule.neg_mem _ line

end
end Tame.Ray.Box

end
