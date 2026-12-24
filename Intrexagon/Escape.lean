module

public import ManyHits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable {K : Knot} {ρ : ℝ}

theorem hits_of_no_escapes (hp : 0 < ρ) (hs : ρ < 1/10)
    (no : ¬ Winding.Total (RayEscape K ρ) 1) : ManyHits K (Option Bool) := by
  obtain ⟨τ,σ,m⟩ := knot_margins K hp
  obtain ⟨f,hf,ef⟩ := knot_cutoff K m.tau_pos hp hs
  refine ⟨ρ,hp,hs,τ,σ,m,?_⟩
  intro R cR eR hclose G cG eG neg pos
  by_contra fail
  apply no
  apply many_escapes_of_no_overlap K m hs hf ef cR eR hclose G cG eG neg pos
  rintro ⟨x,hit,hzero⟩
  obtain ⟨r,hr,a,ha,ea⟩ := (marked_iff K (R := slice R x.2) (f := f)
    (C := red τ) (z := x.1)).mp hit.1
  obtain ⟨s,ht,b,hb,eb⟩ := (marked_iff K (R := slice R x.2) (f := f)
    (C := blue τ) (z := x.1)).mp hit.2
  have lower := (hf.bounds x.1).1.le
  have pr : r ∈ Icc 0 (lastStation K) := ⟨lower.trans hr.1,hr.2⟩
  have ps : s ∈ Icc 0 (lastStation K) := ⟨lower.trans ht.1,ht.2⟩
  exact fail ⟨x,a,b,r,s,hzero,ha,hb,pr,ps,ea,eb,hf.counted _ _ hr.1,hf.counted _ _ ht.1⟩

end
end Tame.Ray.Box

end
