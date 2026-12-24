module

public import Intrexagon.CentralReturn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def FullLower (J : Camera) (K : Knot) (p t x z i : ℝ) :=
  Lower J K p x z i ∧ Full (signal J K p) i t

variable {J : Camera} {K : Knot} {p t x z i : ℝ} {g : ℝ → ℝ}

theorem full_of_both (b : t ∈ bothSet g) : Full g i t :=
  ⟨Or.inr b.2.2,Or.inr ((minus_neg g t).mpr b.2.1)⟩

theorem full_of_plus (p : Plus g i) (q : Plus g t) : Full g i t :=
  ⟨Or.inl p,Or.inr ((minus_neg g t).mpr q)⟩

theorem FullLower.flip (h : FullLower J K p t x z i) :
    FullLower (opposite J) K p t x z i := by
  obtain ⟨⟨y,k,m⟩,full⟩ := h
  exact ⟨⟨y,k,flip_mark m⟩,by rw [opposite_signal]; exact full.neg⟩

theorem FullLower.back (h : FullLower J K p t x z i) :
    FullLower J K.back (-p) (backwards t) x z (backwards i) := by
  refine ⟨h.1.back,h.2.1.imp back_plus back_minus,?_⟩
  have e := h.2.2
  simp only [Far,plus_neg,minus_neg] at e ⊢
  exact e.imp back_minus back_plus

theorem Higher.flip (h : Higher J K p x z i) : Higher (opposite J) K p x z i := by
  obtain ⟨y,k,m⟩ := h
  exact ⟨y,k,flip_mark m⟩

theorem FullLower.plus (h : FullLower J K p t x z i)
    (n : ¬ Minus (signal J K p) t) : Plus (signal J K p) i :=
  h.2.1.resolve_right n

theorem full_left_pos (low : ∃ᶠ i in 𝓝[<] t, FullLower J K p t x z i)
    (n : ¬ Minus (signal J K p) t) : Left (signal J K p) t := by
  intro a at'
  obtain ⟨i,⟨ai,it⟩,l⟩ := frequently_iff.mp low (Ioo_mem_nhdsLT at')
  exact frequently_iff.mp (l.plus n) (Ioo_mem_nhds ai it)

theorem Chosen.mixed_positive (a : Chosen J K p t) (m : AtPlane J K p t x z)
    (n : ¬ Minus (signal J K p) t)
    (low : ∃ᶠ i in 𝓝[<] t, FullLower J K p t x z i)
    (high : ∃ᶠ i in 𝓝[<] t, Higher J K p x z i) : Minor.HasCertificate K := by
  have left := full_left_pos low n
  have ev : ∀ᶠ i in 𝓝 t, 0 ≤ signal J K p i :=
    (not_frequently.mp n).mono fun _ h => le_of_not_gt h
  obtain ⟨u,ut,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem ev
      (Ioi_mem_nhds (show p-1 < t by linarith only [a.pt]))))
  obtain ⟨i,⟨ui,it⟩,l⟩ := frequently_iff.mp low (Ioo_mem_nhdsLT ut)
  obtain ⟨b,⟨ib,bt⟩,y,zy,mb⟩ := frequently_iff.mp high (Ioo_mem_nhdsLT it)
  obtain ⟨c,⟨bc,ct⟩,w,zw,mc⟩ := frequently_iff.mp high (Ioo_mem_nhdsLT bt)
  obtain ⟨e,ez,mi⟩ := l.1
  have pi : p < i+1 := sub_lt_iff_lt_add.mp (sub (show i ∈ Ioo u t from ⟨ui,it⟩)).2
  have rel : Linked J K i b c t p := ⟨⟨ib,bc,ct,a.tp,pi⟩,x,x,e,y,w,z,
    mi,mb,mc,m,ez.trans zw,zy⟩
  have init : Initial (signal J K p) b t := by
    obtain ⟨j,mj,pj⟩ := left b bt
    refine ⟨⟨j,mj,pj.ne'⟩,?_⟩
    rintro r ⟨_,rt⟩ ⟨v,⟨bv,vr⟩,ne⟩
    have ge : 0 ≤ signal J K p v := (sub ⟨ui.trans (ib.trans bv),vr.trans_le rt⟩).1
    exact ⟨v,⟨bv,vr⟩,ge.lt_of_ne ne.symm⟩
  exact a.rules.guard rel init (Or.inl left.plus) (Or.inl (l.plus n))

theorem Chosen.opposed_positive (a : Chosen J K p t) (m : AtPlane J K p t x z)
    (n : ¬ Minus (signal J K p) t)
    (left : ∃ᶠ i in 𝓝[<] t, FullLower J K p t x z i)
    (right : ∃ᶠ i in 𝓝[>] t, FullLower J K p t x z i) : Minor.HasCertificate K := by
  obtain ⟨i,⟨pi,it⟩,li⟩ := frequently_iff.mp left
    (Ioo_mem_nhdsLT (show p-1 < t by linarith only [a.pt]))
  obtain ⟨d,⟨td,dp⟩,ld⟩ := frequently_iff.mp right (Ioo_mem_nhdsGT a.tp)
  obtain ⟨e,ez,mi⟩ := li.1
  obtain ⟨w,wz,md⟩ := ld.1
  have cy := (continuous_snd.tendsto (x,z)).comp (lim_planeSites m)
  have late : ∀ᶠ u in 𝓝 t, w < (planeSites J K p u).2 := cy.eventually (lt_mem_nhds wz)
  have early : ∀ᶠ u in 𝓝 t, e < (planeSites J K p u).2 := cy.eventually (lt_mem_nhds ez)
  obtain ⟨j,lj,⟨ij,jt⟩,wj⟩ := (left.and_eventually ((eventually_mem_set.mpr
    (Ioo_mem_nhdsLT it)).and (late.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨k,lk,⟨tk,kd⟩,ek⟩ := (right.and_eventually ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT td)).and (early.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨v,_,mj⟩ := lj.1
  obtain ⟨u,_,mk⟩ := lk.1
  rw [site_eq mj] at wj
  rw [site_eq mk] at ek
  have rel : Linked J K i j k d p :=
    ⟨⟨ij,jt.trans tk,kd,dp,sub_lt_iff_lt_add.mp pi⟩,x,x,e,v,u,w,mi,mj,mk,md,ek,wj⟩
  exact a.full _ _ _ _ rel (full_of_plus (li.plus n) (lk.plus n))
    (full_of_plus (ld.plus n) (lj.plus n))

theorem Chosen.mixed_left (a : Chosen J K p t) (m : AtPlane J K p t x z)
    (absent : ¬ Minor.HasCertificate K)
    (low : ∃ᶠ i in 𝓝[<] t, FullLower J K p t x z i)
    (high : ∃ᶠ i in 𝓝[<] t, Higher J K p x z i) : t ∈ bothSet (signal J K p) := by
  refine ⟨m.level,Classical.byContradiction ?_,Classical.byContradiction ?_⟩
  · intro n
    exact absent (a.flip.mixed_positive (flip_mark m) (by simpa [opposite_signal] using n)
      (low.mono fun _ u => u.flip) (high.mono fun _ u => u.flip))
  exact fun n => absent (a.mixed_positive m n low high)

theorem Chosen.mixed_right (a : Chosen J K p t) (m : AtPlane J K p t x z)
    (absent : ¬ Minor.HasCertificate K)
    (low : ∃ᶠ i in 𝓝[>] t, FullLower J K p t x z i)
    (high : ∃ᶠ i in 𝓝[>] t, Higher J K p x z i) : t ∈ bothSet (signal J K p) := by
  have both := a.back.mixed_left (back_on m) (fun h => absent h.back)
    ((back_nhds t).1.frequently (low.mono fun _ h => h.back))
    ((back_nhds t).1.frequently (high.mono fun _ h => h.back))
  have h := And.intro (back_plus both.2.1) (back_minus both.2.2)
  rw [back_twice,neg_neg,back_back] at h
  exact ⟨m.level,h⟩

theorem Chosen.opposed (a : Chosen J K p t) (m : AtPlane J K p t x z)
    (absent : ¬ Minor.HasCertificate K)
    (left : ∃ᶠ i in 𝓝[<] t, FullLower J K p t x z i)
    (right : ∃ᶠ i in 𝓝[>] t, FullLower J K p t x z i) : t ∈ bothSet (signal J K p) := by
  refine ⟨m.level,Classical.byContradiction ?_,Classical.byContradiction ?_⟩
  · intro n
    exact absent (a.flip.opposed_positive (flip_mark m) (by simpa [opposite_signal] using n)
      (left.mono fun _ u => u.flip) (right.mono fun _ u => u.flip))
  exact fun n => absent (a.opposed_positive m n left right)

end
end Tame.Level

end
