module

public import EqualSignsFinish
public import StrongPatchDef
public import EqualTaper

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift
noncomputable section
variable {K : Knot} {P I : Set Space}

set_option maxHeartbeats 1600000 in
theorem remove (D : ConeTest K) (marked : Marked D)
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (hp : P ∈ Support.planes K) (sec : SectionInterval K P I) (E : PlaneEquation P)
    (ini : ArmEnd K E.H E.d I false) (term : ArmEnd K (-E.H) (-E.d) I true)
    (records : ∀ x : D.S, (D.base x).val ∈ sectionBox I →
      WithinIntervals K D.w x.val.1 I I ∧ (∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P) ∧
        SparseSix K (timesOf D.hw D.hs x.val) P)
    {O : Set FourPoints} (op : IsOpen O) (sub : D.B ∩ sectionBox I ⊆ O) :
    ∃ Z, D.Removed Z ∧ D.B ∩ sectionBox I ⊆ interior Z ∧ Z ⊆ O := by
  have compact := sectionBox_compact sec (listed_closed hp)
  obtain ⟨A,ca,lv,ao⟩ := exists_compact_between (D.bcompact.inter_right compact.isClosed) op sub
  let V₀ := interior A
  have ov₀ : IsOpen V₀ := isOpen_interior
  have near (x : D.S) (inside : (D.base x).val ∈ sectionBox I) :
      D.exactZone E I V₀ ∈ 𝓝 x.val := by
    obtain ⟨_,on,sp⟩ := records x inside
    have cv : Continuous (fun z : TestPoint D.τ => vertices K D.w z.1) :=
      (vertices_continuous K D.w).comp continuous_fst
    exact inter_mem (cv.continuousAt.preimage_mem_nhds (ov₀.mem_nhds (lv ⟨(D.base x).property,inside⟩)))
      (D.no_new_near (x := x) E sec marked.reg inside on sp)
  obtain ⟨U,ou,lu,δ,pδ,safe⟩ := D.lift_near compact (D.exactZone E I V₀) near
  obtain ⟨S,os,is,choosePatch⟩ := marked.patch hp sec ou lu op ca ao lv
  have budget : 0 < min (D.η/2) δ := lt_min (half_pos D.he) pδ
  obtain ⟨d,pd,bound⟩ := D.shiftFrame_small E.n (half_pos budget)
  obtain ⟨V,ov,iv,vs,r,cr,small,fix,extra,signs,out,bdy⟩ :=
    Common.taper sec E ini term pd os is
  obtain ⟨Z,α,patch⟩ := choosePatch V ov iv vs bdy
  obtain ⟨F,cf,cont,hit,off,C,pc,low⟩ := D.combinedField E seam budget cr
    (fun i x s hs => (bound (fun _ => r) (fun _ => small) i x s hs).le)
    patch.cont patch.compact patch.unit patch.zero
  have init := safe (F 0) (fun i v s hs =>
    (low 0 (by simpa using pc) i v s hs).trans (min_le_right _ _))
  have no := D.eliminate_patch E patch sec marked.reg records ov iv ov₀ fix extra @signs out
    cf hit (fun z hz here => init z hz here.1)
  have smallE : ∀ᶠ e : ℝ in 𝓝 0, |e| < C :=
    (continuous_abs.tendsto (0:ℝ)).eventually_lt_const (by simpa using pc)
  obtain ⟨e,pos,sm,free⟩ := (eventually_mem_nhdsWithin.and
    ((smallE.and no).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  exact ⟨Z,⟨patch.compact,patch.saturated,
    F e,cont e,fun i v s hs => (low e sm i v s hs).trans (min_le_left _ _),
    fun i v h s => off i v h e s,free pos⟩,patch.covered,patch.sub.trans inter_subset_right⟩

end
end Tame.Ray.Box.ConeTest

end
