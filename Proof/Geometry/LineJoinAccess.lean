module

public import Lateral
public import LateralAccess
public import PentagonTests

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} {c : A.Cluster m n E a other}

theorem Lateral.cross_access (B : c.Lateral) {t : ℝ} (ac : c.across (K.curve t)) :
    (∀ᶠ u in 𝓝 t, K.curve u ∈ A.P) ∧
      (∃ᶠ u in 𝓝 t, B.F (K.curve u) < B.d) ∧ (∃ᶠ u in 𝓝 t, B.d < B.F (K.curve u)) := by
  obtain ⟨on,inactive,s,X,eq,hx,_,str⟩ := ac
  have cp := listed_closed A.pin.listed
  have ht : K.curve t ∈ A.P := by
    rw [← eq]
    exact interior_subset (s := K.curve ⁻¹' A.P) str.1
  have inside : t ∈ interior (K.curve ⁻¹' A.P) :=
    flat_of_inactive cp ht inactive
  obtain ⟨_,neg,pos⟩ := Triangle.straddle_access (B.zero _ hx)
    (show B.F (K.curve s) = B.d by rw [eq]; exact B.zero _ on) B.nontrivial str
  exact ⟨mem_interior_iff_mem_nhds.mp inside,
    transfer_often (R := fun y => B.F y < B.d) eq neg,
    transfer_often (R := fun y => B.d < B.F y) eq pos⟩

namespace Lateral
variable (B : c.Lateral)

def height (t : ℝ) : ℝ := B.F (K.curve t) - B.d

theorem continuous : Continuous B.height :=
  (B.F.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const

theorem small_values {t : ℝ} (ac : c.across (K.curve t))
    (U : Set ℝ) (hu : U ∈ 𝓝 t) (v : ℝ) :
    ∀ᶠ r : ℝ in 𝓝 0, ∃ s ∈ U, K.curve s ∈ A.P ∧ B.height s = r*v := by
  obtain ⟨near,neg,pos⟩ := B.cross_access ac
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu near)
  obtain ⟨p,lt,hp⟩ := (neg.and_eventually (Ioo_mem_nhds ha hb)).exists
  obtain ⟨q,gt,hq⟩ := (pos.and_eventually (Ioo_mem_nhds ha hb)).exists
  have cv : Tendsto (fun r : ℝ => r*v) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.mul (continuous_const (y := v))).tendsto (0 : ℝ)
  filter_upwards [cv.eventually (Ioo_mem_nhds (sub_neg.mpr lt) (sub_pos.mpr gt))] with r hr
  obtain ⟨s,hs,hit⟩ := isPreconnected_Ioo.intermediate_value hp hq B.continuous.continuousOn
    (show r*v ∈ Icc (B.height p) (B.height q) from ⟨hr.1.le,hr.2.le⟩)
  exact ⟨s,(sub hs).1,(sub hs).2,hit⟩

end Lateral

theorem Lateral.off_access (B : c.Lateral) {t : ℝ}
    (cl : t ∈ closure (interior (K.curve ⁻¹' A.P) \ K.curve ⁻¹' through K c.l)) :
    ∃ᶠ v in 𝓝 t, K.curve v ∈ A.P ∧ B.F (K.curve v) ≠ B.d := by
  intro never
  obtain ⟨v,bad,inside,off⟩ := mem_closure_iff_nhds.mp cl _ never
  have on : K.curve v ∈ A.P := interior_subset (s := K.curve ⁻¹' A.P) inside
  exact bad ⟨on,fun e => off (B.exact_on _ on e)⟩

theorem Lateral.one_access (B : c.Lateral) (free : c.freeLine)
    {t : ℝ} (u : Fin 6) (eq : K.curve (c.t u) = K.curve t)
    (first : K.curve t ≠ K.curve (c.t (modelToCyclic c.i)))
    (second : K.curve t ≠ K.curve (c.t (modelToCyclic c.j))) :
    ∃ᶠ v in 𝓝 t, K.curve v ∈ A.P ∧ B.F (K.curve v) ≠ B.d := by
  apply transfer_often (R := fun y => y ∈ A.P ∧ B.F y ≠ B.d) eq
  have hi : u ≠ modelToCyclic c.i := fun e => first (eq.symm.trans (congrArg (K.curve ∘ c.t) e))
  have hj : u ≠ modelToCyclic c.j := fun e => second (eq.symm.trans (congrArg (K.curve ∘ c.t) e))
  exact B.off_access (free.2.2 u hi hj)

theorem Lateral.unit_in_plane (B : c.Lateral)
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (eqn : A.P = {x | H x = d}) :
    ∃ n : Space, H n = 0 ∧ B.F n = 1 := by
  obtain ⟨p,on,ne⟩ := B.nontrivial
  have h0 := c.on_plane 0
  rw [eqn] at h0 on
  refine ⟨(B.F p-B.d)⁻¹ • (p-K.curve (c.t 0)),?_,?_⟩
  · rw [map_smul,map_sub,show H p = d from on,show H (K.curve (c.t 0)) = d from h0,
      sub_self,smul_zero]
  · rw [map_smul,map_sub,B.vanishes,smul_eq_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ne)]

theorem line_station (K : Knot) (l : LineParam) :
    ∃ D : Space →ₗ[ℝ] ℝ, Set.InjOn D (through K l) := by
  have nz : l.2.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  obtain ⟨D,hD⟩ := Module.Projective.exists_dual_eq_one ℝ nz
  refine ⟨D,?_⟩
  intro x hx y hy eq
  have diff : x-y ∈ Submodule.span ℝ {l.2.val} := by
    simpa only [sub_sub_sub_cancel_right] using
      (Submodule.span ℝ {l.2.val}).sub_mem
        (show x-K.curve l.1 ∈ _ from hx) (show y-K.curve l.1 ∈ _ from hy)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp diff
  have z := congrArg D hr
  rw [map_smul,map_sub,eq,sub_self,hD,smul_eq_mul,mul_one] at z
  rw [z,zero_smul] at hr
  exact sub_eq_zero.mp hr.symm

private theorem one_left (i j r s : Fin 5) (ij : i ≠ j) (rs : r ≠ s)
    (ri : r ≠ i) (rj : r ≠ j) (si : s ≠ i) (sj : s ≠ j) :
    ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧
      ∀ b : Fin 5, b ≠ k → b ≠ i → b ≠ j → b = r ∨ b = s := by
  let S : Finset (Fin 5) := {i,j,r,s}
  have size : S.card = 4 := by
    simp [S,ij,rs,ri.symm,rj.symm,si.symm,sj.symm]
  have one : Sᶜ.card = 1 := by simp [Finset.card_compl,size]
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp one
  have mem : k ∉ S := Finset.mem_compl.mp (by rw [hk]; simp)
  simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at mem
  refine ⟨k,mem.1,mem.2.1,?_⟩
  intro b bk bi bj
  have h : b ∉ Sᶜ := by rw [hk]; simpa using bk
  have mem : b ∈ S := by simpa only [Finset.mem_compl,not_not] using h
  simpa [S,bi,bj] using mem

theorem two_across (free : c.freeLine) {p : Fin 5 → ℝ} {i j : Fin 5}
    (cover : ∀ u : Fin 6, ∃ b, K.curve (p b) = K.curve (c.t u))
    (ij : i ≠ j)
    (hi : K.curve (p i) = K.curve (c.t (modelToCyclic c.i)))
    (hj : K.curve (p j) = K.curve (c.t (modelToCyclic c.j))) :
    ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧
      ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)) := by
  obtain ⟨v,w,ne,av,aw⟩ := free.2.1
  rw [c.frame_points,c.frame_points] at ne
  rw [c.frame_points] at av aw
  obtain ⟨r,hr⟩ := cover (Split.frameIndex v)
  obtain ⟨s,hs⟩ := cover (Split.frameIndex w)
  rw [← hr] at av
  rw [← hs] at aw
  rw [← hr,← hs] at ne
  obtain ⟨_,si,sj⟩ := c.limiting_signs
  have ai : K.curve (p i) ∈ K.activeImage A.P := by
    rw [hi]; exact side_active (listed_closed A.pin.listed) E (c.on_plane _) si
  have aj : K.curve (p j) ∈ K.activeImage A.P := by
    rw [hj]; exact side_active (listed_closed A.pin.listed) E (c.on_plane _) sj
  have rs : r ≠ s := fun e => ne (congrArg (K.curve ∘ p) e)
  obtain ⟨k,ki,kj,others⟩ := one_left i j r s ij rs
    (fun e => av.2.1 (e.symm ▸ ai)) (fun e => av.2.1 (e.symm ▸ aj))
    (fun e => aw.2.1 (e.symm ▸ ai)) (fun e => aw.2.1 (e.symm ▸ aj))
  refine ⟨k,ki,kj,?_⟩
  intro b bk bi bj
  rcases others b bk bi bj with rfl|rfl
  · exact av
  · exact aw

end
end Tame.Ray.Box.ScaleArray.Cluster

end
