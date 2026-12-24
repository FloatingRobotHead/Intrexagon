module

public import Intrexagon.ChosenView

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Set Placed
noncomputable section

def Approaches (P : ℝ → Prop) (i : ℝ) := ∃ᶠ u in 𝓝 i, P u

def Changes (f : ℝ → ℝ) (P : ℝ → Prop) (i : ℝ) :=
  (∃ᶠ u in 𝓝 i, P u ∧ f u < 0) ∧ (∃ᶠ u in 𝓝 i, P u ∧ 0 < f u)

variable {F : ℝ → ℝ → ℝ} {i p : ℝ} {P : ℝ → Prop}

theorem strict_approach (q : Continuous (fun u => F u p))
    (m : ∃ᶠ u in 𝓝 i, Approaches P u ∧ F u p < 0) : ∃ᶠ u in 𝓝 i, P u ∧ F u p < 0 := by
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨V,sub,op,im⟩ := mem_nhds_iff.mp hu
  obtain ⟨v,mv,d,h⟩ := frequently_iff.mp m (op.mem_nhds im)
  obtain ⟨u,⟨uv,k⟩,e⟩ := frequently_iff.mp d (inter_mem (op.mem_nhds mv)
    ((q.tendsto v) (Iio_mem_nhds h)))
  exact ⟨u,sub uv,e,k⟩

theorem Changes.actual {f : ℝ → ℝ} (q : Continuous f) (m : Changes f (Approaches P) i) :
    Changes f P i := by
  constructor
  · exact strict_approach (F := fun u _ => f u) (p := 0) q m.1
  have h : ∃ᶠ u in 𝓝 i, Approaches P u ∧ -f u < 0 := by simpa using m.2
  simpa using strict_approach (F := fun u _ => -f u) (p := 0) q.neg h

theorem solve_near (first : ∀ v, Continuous (fun u => F u v)) (second : ∀ u, Continuous (F u))
    (allowed : Approaches P i) (off : ∃ᶠ v in 𝓝 p, F i v ≠ 0)
    (split : (Minus (F i) p ∧ Plus (F i) p) ∨ Changes (fun u => F u p) (Approaches P) i) :
    ∃ᶠ w : ℝ × ℝ in 𝓝 (i,p), P w.1 ∧ F w.1 w.2 = 0 := by
  apply frequently_iff.mpr
  intro S m
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨a,b,hp,within⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  have win := isOpen_Ioo.mem_nhds hp
  have ready : ∃ u ∈ U, P u ∧ ∃ v ∈ Ioo a b, ∃ w ∈ Ioo a b, F u v < 0 ∧ 0 < F u w := by
    rcases split with ⟨low,high⟩|two
    · obtain ⟨v,q,l⟩ := frequently_iff.mp low win
      obtain ⟨w,r,h⟩ := frequently_iff.mp high win
      obtain ⟨u,⟨um,ln,hn⟩,pu⟩ := frequently_iff.mp allowed (inter_mem hu (inter_mem
        (((first v).tendsto i) (Iio_mem_nhds l)) (((first w).tendsto i) (Ioi_mem_nhds h))))
      exact ⟨u,um,pu,v,q,w,r,ln,hn⟩
    obtain ⟨v,q,ne⟩ := frequently_iff.mp off win
    have r := two.actual (first p)
    rcases ne.lt_or_gt with n|z
    · obtain ⟨u,⟨um,ln⟩,pu,up⟩ := frequently_iff.mp r.2
        (inter_mem hu (((first v).tendsto i) (Iio_mem_nhds n)))
      exact ⟨u,um,pu,v,q,p,hp,ln,up⟩
    obtain ⟨u,⟨um,hn⟩,pu,un⟩ := frequently_iff.mp r.1
      (inter_mem hu (((first v).tendsto i) (Ioi_mem_nhds z)))
    exact ⟨u,um,pu,p,hp,v,q,un,hn⟩
  obtain ⟨u,um,pu,v,vm,w,wm,n,z⟩ := ready
  obtain ⟨r,rm,eq⟩ := isPreconnected_Ioo.intermediate_value vm wm (second u).continuousOn
    (show (0:ℝ) ∈ Icc (F u v) (F u w) from ⟨n.le,z.le⟩)
  exact ⟨(u,r),sub ⟨um,within rm⟩,pu,eq⟩

end
end Tame.Chord

end
