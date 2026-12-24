module

public import Intrexagon.CutShapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Confined (J : Camera) (K : Knot) (p L t : ℝ) (Q : Pt → Prop) :=
  ∀ i ∈ Ico L t, proj J K p i = proj J K p t → ∀ᶠ u in 𝓝 i, Q (proj J K p u)

variable {J : Camera} {K : Knot} {p L t R x : ℝ} {m : Mode} {Q : Pt → Prop}

theorem Target.confine (s : Target J K p L t R) (q : Confined J K p L t Q)
    (xt : x < t) :
    ∀ᶠ l in 𝓝 t, ¬ Q (proj J K p l) → ∀ i ∈ Ico L t, proj J K p i = proj J K p l → x < i := by
  let f := proj J K p
  let E := Icc L x ∩ (interior {u | Q (f u)})ᶜ
  have cp : IsCompact E := isCompact_Icc.inter_right isOpen_interior.isClosed_compl
  have inc : E ⊆ Icc L R := fun _ a => ⟨a.1.1,a.1.2.trans (xt.trans s.tr).le⟩
  have cl := (cp.image_of_continuousOn (s.cont_proj.mono inc)).isClosed
  have miss : f t ∉ f '' E := by
    rintro ⟨i,⟨⟨li,ix⟩,no⟩,e⟩
    exact no (mem_interior_iff_mem_nhds.mpr (q i ⟨li,ix.trans_lt xt⟩ e))
  have cv : Tendsto f (𝓝 t) (𝓝 (f t)) := ((s.live _ ⟨s.lt.le,s.tr.le⟩).near
    tendsto_const_nhds tendsto_id).2.2
  filter_upwards [cv.eventually (cl.isOpen_compl.mem_nhds miss)] with l h n i hi eq
  by_contra! ix
  apply h
  refine ⟨i,⟨⟨hi.1,ix⟩,?_⟩,eq⟩
  intro z
  have hi : i ∈ {u | Q (f u)} := interior_subset z
  apply n
  rw [← eq]
  exact hi

theorem Target.pick_outer (s : Target J K p L t R)
    (cpB : ∀ {d}, t < d → IsCompact (Bset J K p m L t d R))
    (near : ∀ {x}, x < t → ∀ᶠ l in 𝓝 t, ¬ Q (proj J K p l) →
      ∀ i ∈ Ico L t, ∀ j ∈ Ioc t R, StraddleB J K p m i j → proj J K p i = proj J K p l → x < i)
    (b : Across t (StraddleB J K p m)) (xt : x < t) :
    ∃ l d, x < l ∧ l ∈ Ico L t ∧ d ∈ Ioc t R ∧ StraddleB J K p m l d ∧
      (Q (proj J K p l) ∨ Outer J K p m L l t d R) := by
  obtain ⟨u,w,⟨ut,tw⟩,ok⟩ := mem_nhds_iff_exists_Ioo_subset.mp (near xt)
  obtain ⟨l,⟨ml,lt⟩,d,⟨td,dr⟩,g⟩ := b _ (max_lt (max_lt s.lt xt) ut) _ s.tr
  obtain ⟨⟨ll,xl⟩,ul⟩ := (max_lt_iff.mp ml).imp_left max_lt_iff.mp
  by_cases e : Q (proj J K p l)
  · exact ⟨l,d,xl,⟨ll.le,lt⟩,⟨td,dr.le⟩,g,Or.inl e⟩
  obtain ⟨j,y,mem,same,lo⟩ := s.fiber_min (cpB td) (l := l)
    ⟨⟨ll.le,lt⟩,⟨le_rfl,dr.le⟩,g⟩
  obtain ⟨jm,⟨dy,yr⟩,h⟩ := mem
  have xj := ok ⟨ul,lt.trans tw⟩ e j jm y ⟨td.trans_le dy,yr⟩ h same
  refine ⟨j,y,xj,jm,⟨td.trans_le dy,yr⟩,h,Or.inr ?_⟩
  rintro i k ⟨im,⟨yk,kr⟩,hit⟩ eq
  exact lo _ _ ⟨im,⟨dy.trans yk,kr⟩,hit⟩ (eq.trans same)

theorem Target.choose_cut (s : Target J K p L t R)
    (cpF : ∀ {l}, l < t → IsCompact (Fset J K p m L l t R))
    (cpB : ∀ {d}, t < d → IsCompact (Bset J K p m L t d R))
    (near : ∀ {x}, x < t → ∀ᶠ l in 𝓝 t, ¬ Q (proj J K p l) →
      ∀ i ∈ Ico L t, ∀ j ∈ Ioc t R, StraddleB J K p m i j → proj J K p i = proj J K p l → x < i)
    (b : Across t (StraddleB J K p m)) (f : Across t (StraddleF J K p m))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w), Shape J K p m L l t r R Q := by
  obtain ⟨j,⟨mj,jt⟩,y,⟨ty,yr⟩,bb⟩ := b _ (max_lt s.lt ut) _ s.tr
  obtain ⟨i,⟨mi,it⟩,c,⟨tc,cy⟩,ff⟩ := f _ (max_lt s.lt ut) _ (lt_min ty (lt_min s.tr tw))
  obtain ⟨l,d,il,⟨ll,lt⟩,⟨td,dr⟩,g,good⟩ := s.pick_outer cpB near b it
  obtain ⟨cy',cs⟩ := lt_min_iff.mp cy
  have ic : (i,c) ∈ Fset J K p m L l t R :=
    ⟨⟨(max_lt_iff.mp mi).1.le,il.le⟩,⟨tc,(cy'.trans yr).le⟩,ff⟩
  obtain ⟨a,r,first⟩ := FirstF.of_compact (cpF lt) ⟨_,ic⟩
  have rc := first.first i c ic
  have ry := rc.trans_lt cy'
  have tr := first.mem.2.1.1
  have jy : (j,y) ∈ Bset J K p m L t r R :=
    ⟨⟨(max_lt_iff.mp mj).1.le,jt⟩,⟨ry.le,yr.le⟩,bb⟩
  obtain ⟨x,z,last⟩ := LastB.of_compact (cpB tr) ⟨_,jy⟩
  have jx := last.last j y jy
  rcases cut_shapes first last lt td.le dr g good with a'|b'
  · exact ⟨l,⟨mi.trans il,lt⟩,r,⟨tr,rc.trans_lt cs⟩,a'⟩
  exact ⟨x,⟨mj.trans_le jx,last.mem.1.2⟩,r,⟨tr,rc.trans_lt cs⟩,b'⟩

theorem ClearArc.choose (s : ClearArc J K p L t R) (q : Confined J K p L t Q)
    (b : Across t (StraddleB J K p m)) (f : Across t (StraddleF J K p m))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w), Shape J K p m L l t r R Q := by
  apply s.choose_cut (fun lt => s.Fcompact s.v s.fail s.left lt)
    (fun tr => s.Bcompact s.v s.fail s.right tr) _ b f ut tw
  intro x xt
  filter_upwards [s.confine q xt] with l w n i mi _ _ _ eq using w n i mi eq

end
end Tame.Level

end
