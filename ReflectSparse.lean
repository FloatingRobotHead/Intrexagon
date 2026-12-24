module

public import ConeLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Displacement
open Set Filter Topology
noncomputable section

theorem vanishing_pair {r : Columns} {i j : Vertex} {q : Heights} (ne : i ≠ j)
    (d : det (r i) (r j) ≠ 0) (support : ∀ k, q k ≠ 0 → k = i ∨ k = j)
    (zero : mix r q = 0) : ∀ k, q k = 0 := by
  let p (k : Vertex) := k = i ∨ k = j
  have cov : Covers p p i j := fun _ h => h.elim id id
  have al : ∀ k, Allowed (p k) (p k) (q k) :=
    fun k => ⟨fun a => support k a.ne',fun a => support k a.ne⟩
  rw [mix_eq_pair ne cov r al] at zero
  obtain ⟨qi,qj⟩ := cramer_unique d zero
  intro k
  by_contra nk
  rcases support k nk with rfl | rfl
  · exact nk (by simpa [det] using qi.symm)
  exact nk (by simpa [det] using qj.symm)

end
end Tame.Displacement

namespace Tame.Ray.Box.ConeTest
open Displacement Filter Topology Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K) {P : Set Space} {x : D.S}

theorem near_zero (real : D.Real x.val) (sp : SparseSix K (timesOf D.hw D.hs x.val) P) :
    ∀ᶠ z in 𝓝 x.val, ∀ h : Heights,
      (∀ i, K.curve (D.time x.val i) ∉ K.activeImage P → h i = 0) →
      mix (D.cols z) h = 0 → ∀ i, h i = 0 := by
  obtain ⟨i,j,ne,cov⟩ := sp
  have indep := (det_tendsto (D.cols_cont_at real i).tendsto
    (D.cols_cont_at real j).tendsto).eventually_ne (D.cols_independent real i j ne)
  filter_upwards [indep] with z ind h vanish zero
  exact vanishing_pair ne ind (fun k nz => cov k (by_contra fun off => nz (vanish k off))) zero

theorem inactive_heights (E : PlaneEquation P)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P) :
    ∀ᶠ z in 𝓝 x.val, ∀ i, K.curve (D.time x.val i) ∉ K.activeImage P →
      E.H (K.curve (D.time z i)) - E.d = 0 := by
  simp only [eventually_all]
  intro i off
  have f := flat_of_inactive E.closed (on (modelToCyclic i)) off
  filter_upwards [((D.time_cont i).tendsto x.val).eventually
    (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp f))] with z m
  have p : K.curve (D.time z i) ∈ P := m
  rw [E.plane] at p
  exact sub_eq_zero.mpr p

theorem near_plane (E : PlaneEquation P) (reg : D.Regular)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P) :
    ∀ᶠ z in 𝓝 x.val, z ∈ D.S → ∀ i, K.curve (timesOf D.hw D.hs z i) ∈ P := by
  have real := reg.real _ x.property
  filter_upwards [D.near_zero (x := x) real sp,D.inactive_heights (x := x) E on,
    D.shifted_mix (fun _ _ => 0) E.H E.d real (reg.interior _ x.property)] with z rigid vanish hit hz i
  have sol : z ∈ D.shifted (fun _ _ => 0) 1 := by
    simpa only [S,RawTest,shifted,contactSet,moved,smul_zero,sub_zero] using hz
  have eq : mix (D.cols z) (fun k => E.H (K.curve (D.time z k)) - E.d) = 0 := by
    simpa only [div_one,target,map_zero,zero_div,Prod.mk_zero_zero] using hit _ one_pos sol
  obtain ⟨k,rfl⟩ := (Finite.surjective_of_injective modelToCyclic_injective) i
  rw [E.plane]
  exact sub_eq_zero.mp (rigid _ vanish eq k)

end
end Tame.Ray.Box.ConeTest

end
