module

public import Intrexagon.CoincidentGraph
public import Intrexagon.ViewChart
public import Tame.SupportPlanes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support
noncomputable section

def normal (J : Camera) (m d : ℝ) := J.Y - m • J.X - d • J.L

def crossRow (J : Camera) (x : ℝ) := J.X - x • J.L

variable {J : Camera} {K : Knot} {p i j k x m d : ℝ} {u v n : Space}

theorem axes (a : Faithful J) :
    ∃ n : Space, J.L n = 0 ∧ J.X n = 0 ∧ J.Y n = 1 := by
  obtain ⟨A,e⟩ := frame_equiv a
  obtain ⟨n,h⟩ := A.surjective (0,0,1)
  rw [e] at h
  exact ⟨n,by simpa using h⟩

theorem normal_axis (e : J.L n = 0 ∧ J.X n = 0 ∧ J.Y n = 1) : normal J m d n = 1 := by
  simp [normal,e.1,e.2.1,e.2.2]

theorem cross_row (h : front J K p i) :
    crossRow J x (ray K p i) = J.L (ray K p i) * ((proj J K p i).1 - x) := by
  simp only [crossRow,sub_apply,smul_apply,smul_eq_mul,
    proj,alt,mul_sub,mul_inv_cancel_left₀ (ne_of_gt h),mul_comm x]

theorem lifted_span (e : J.L n = 0 ∧ J.X n = 0 ∧ J.Y n = 1)
    (li : front J K p i) (lj : front J K p j) (lk : front J K p k)
    (ht : alt J K p i ≠ alt J K p j)
    (same : (proj J K p j).1 = (proj J K p i).1)
    (diff : (proj J K p k).1 ≠ (proj J K p i).1) :
    Submodule.span ℝ {K.curve j-K.curve i,K.curve k-K.curve i,n} = ⊤ := by
  have eq (r : ℝ) : K.curve r - K.curve i = ray K p r - ray K p i :=
    (sub_sub_sub_cancel_right _ _ _).symm
  rw [eq j,eq k]
  refine Arc.span_with_normal (H := crossRow J (proj J K p i).1)
    (n := ray K p k - ray K p i) (u := n) (v := ray K p j - ray K p i)
    ?_ ?_ ?_ ?_ (Arc.off_span J.L e.1 ?_) (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · erw [map_sub,cross_row li,cross_row lk,sub_self,mul_zero,sub_zero]
    exact mul_ne_zero (ne_of_gt lk) (sub_ne_zero.mpr diff)
  · simp [crossRow,e.1,e.2.1]
  · erw [map_sub,cross_row li,cross_row lj,same,sub_self,mul_zero,mul_zero,sub_zero]
  · exact fun z => one_ne_zero (e.2.2.symm.trans (z ▸ map_zero J.Y))
  rw [map_sub]
  exact sub_ne_zero.mpr fun r => ht (congrArg Inv.inv r.symm)

theorem signed_reading (h : front J K p i) :
    normal J m d (K.curve i) - normal J m d (K.curve p) =
      J.L (ray K p i) * ((proj J K p i).2 - (m * (proj J K p i).1 + d)) := by
  rw [← map_sub]
  change normal J m d (ray K p i) = _
  simp only [normal,sub_apply,smul_apply,smul_eq_mul,
    proj,alt,mul_sub,mul_add,mul_left_comm (J.L _) m,mul_inv_cancel_left₀ (ne_of_gt h)]
  ring

theorem three_listed (a : Faithful J)
    (si : front J K p i) (sj : front J K p j) (sk : front J K p k)
    (ht : alt J K p i ≠ alt J K p j) (same : proj J K p i = proj J K p j)
    (diff : (proj J K p k).1 ≠ (proj J K p j).1)
    (ej : (proj J K p j).2 = m*(proj J K p j).1+d)
    (ek : (proj J K p k).2 = m*(proj J K p k).1+d)
    (y : ∀ᶠ u in 𝓝 i, (proj J K p u).2 ≤ m*(proj J K p u).1+d)
    (z : ∀ᶠ u in 𝓝 j, m*(proj J K p u).1+d ≤ (proj J K p u).2)
    (v : ∀ᶠ u in 𝓝 k, (proj J K p u).2 ≤ m*(proj J K p u).1+d) :
    {x | normal J m d x = normal J m d (K.curve p)} ∈ planes K ∧
      normal J m d (K.curve i) = normal J m d (K.curve p) := by
  obtain ⟨n,e⟩ := axes a
  have q := lifted_span e si sj sk ht (by rw [same]) (by rwa [same])
  let F := normal J m d
  have hit {u : ℝ} (f : front J K p u) (w : (proj J K p u).2 = m*(proj J K p u).1+d) :
      F (K.curve u) = F (K.curve p) := by
    apply sub_eq_zero.mp
    rw [show F = normal J m d from rfl,signed_reading f,w,sub_self,mul_zero]
  have ei := hit si (by rw [same]; exact ej)
  have below {t : ℝ} (h : front J K p t)
      (r : ∀ᶠ u in 𝓝 t, (proj J K p u).2 ≤ m*(proj J K p u).1+d) :
      ∀ᶠ u in 𝓝 t, F (K.curve u) ≤ F (K.curve p) := by
    filter_upwards [r,(h.near tendsto_const_nhds tendsto_id).1] with u l g
    apply sub_nonpos.mp
    rw [show F = normal J m d from rfl,signed_reading (show front J K p u from g)]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt g) (sub_nonpos.mpr l)
  refine ⟨⟨F,F (K.curve p),![i,j,k],n,rfl,normal_axis e,q,?_,?_⟩,ei⟩
  · intro w
    fin_cases w
    · exact ei
    · exact hit sj ej
    exact hit sk ek
  intro w
  fin_cases w
  · exact .inr (below si y)
  · left
    filter_upwards [z,(sj.near tendsto_const_nhds tendsto_id).1] with u l g
    apply sub_nonneg.mp
    change F (K.curve u) - F (K.curve p) ≥ 0
    rw [show F = normal J m d from rfl,signed_reading (show front J K p u from g)]
    exact mul_nonneg (le_of_lt g) (sub_nonneg.mpr l)
  exact .inr (below sk v)

variable {S T : Set ℝ} {M : NNReal} {l r : ℝ}

theorem low_support {B : ℝ} (hi : front J K p i)
    (cover : ∀ᶠ x in 𝓝 (proj J K p i).1, ∃ y ∈ T, proj J K p y = (x,m*x+d))
    (test : ∀ᶠ x in 𝓝 i, ∀ y ∈ T, ConeBound J K p B x y) :
    ∀ᶠ x in 𝓝 i, (proj J K p x).2 ≤ m*(proj J K p x).1+d := by
  filter_upwards [test,(hi.near tendsto_const_nhds tendsto_id).2.2.fst_nhds.eventually cover] with x b v
  obtain ⟨y,h,eq⟩ := v
  have w := b _ h
  dsimp only [id] at eq
  simpa only [ConeBound,eq,sub_self,abs_zero,mul_zero,sub_nonpos] using w

theorem common_pair (e : (x,m*x+d) ∈ common J K p S T) :
    ∃ i ∈ S, ∃ j ∈ T, proj J K p i = (x,m*x+d) ∧ proj J K p j = (x,m*x+d) := by
  obtain ⟨⟨i,j⟩,⟨⟨mi,mj⟩,z⟩,w⟩ := e
  exact ⟨i,mi,j,mj,w,(show proj J K p i = proj J K p j from z).symm.trans w⟩

theorem Patch.listed (h : Patch J K p M S T)
    (a : Faithful J) (lr : l < r)
    (seg : ∀ x ∈ Icc l r, (x,m*x+d) ∈ common J K p S T) :
    {z | normal J m d z = normal J m d (K.curve p)} ∈ planes K ∧
      ∃ i ∈ S, normal J m d (K.curve i) = normal J m d (K.curve p) := by
  obtain ⟨x,lx,xr⟩ := exists_between lr
  obtain ⟨y,xy,yr⟩ := exists_between xr
  obtain ⟨i,mi,j,mj,ai,aj⟩ := common_pair (seg x ⟨lx.le,xr.le⟩)
  obtain ⟨k,mk,_,_,ak,_⟩ := common_pair (seg y ⟨(lx.trans xy).le,yr.le⟩)
  have cover {u z : ℝ} (hu : proj J K p u = (z,m*z+d)) (lz : l < z) (zr : z < r) :
      ∀ᶠ s in 𝓝 (proj J K p u).1, ∃ w ∈ T, proj J K p w = (s,m*s+d) := by
    rw [hu]
    filter_upwards [Icc_mem_nhds lz zr] with s ms
    obtain ⟨_,_,w,mw,_,ew⟩ := common_pair (seg _ ms)
    exact ⟨w,mw,ew⟩
  have high : ∀ᶠ u in 𝓝 j, m*(proj J K p u).1+d ≤ (proj J K p u).2 := by
    have c := (h.lt _ mj).near tendsto_const_nhds tendsto_id
    filter_upwards [h.second _ mj,c.2.2.fst_nhds.eventually
      (show Icc l r ∈ 𝓝 (proj J K p j).1 by rw [aj]; exact Icc_mem_nhds lx xr)] with u b eye
    obtain ⟨v,mv,_,_,eq,_⟩ := common_pair (seg _ eye)
    dsimp only [id] at eq
    simpa only [ConeBound,eq,sub_self,abs_zero,mul_zero,sub_nonpos] using b _ mv
  obtain ⟨listed,hit⟩ := three_listed a (h.ls _ mi) (h.lt _ mj) (h.ls _ mk) (h.nz _ mi _ mj)
    (ai.trans aj.symm) (by rw [ak,aj]; exact xy.ne') (m:=m) (d:=d) (by rw [aj]) (by rw [ak])
    (low_support (h.ls _ mi) (cover ai lx xr) (h.first _ mi)) high
    (low_support (h.ls _ mk) (cover ak (lx.trans xy) yr) (h.first _ mk))
  exact ⟨listed,i,mi,hit⟩

end
end Tame.Graph

end
