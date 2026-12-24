module

public import Intrexagon.SlopeEquation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p a c x y z t : ℝ} {U : Pt}

theorem on_front (m : AtPlane J K p a x y) : front J K p a := positive m

theorem on_alt (m : AtPlane J K p a x y) : alt J K p a = y :=
  (eq_inv_of_mul_eq_one_left m.denom).symm

theorem on_proj (m : AtPlane J K p a x y) : proj J K p a = (x,0) := by
  simp only [proj,on_alt m,m.horiz,show J.Y (ray K p a) = 0 from m.level,mul_zero]

structure Scope (J : Camera) (K : Knot) (p : ℝ) : Prop where
  flat : Flat (signal J K p) p
  solve : ∀ {a c x y z : ℝ}, AtPlane J K p a x y → AtPlane J K p c x z → y ≠ z →
    ∀ {P : ℝ → Prop}, (∀ u ∈ keep (signal J K p) a, Approaches P u) →
    ∀ k, ∃ᶠ w : ℝ × ℝ in 𝓝 (a,p), P w.1 ∧ equation J K p c x k w.1 w.2 = 0

theorem scope (h : Chosen J K p t) : Scope J K p :=
  ⟨h.flat,fun {_ _ _ _ _} m n ne {_} preserve k => slope_near h m n ne preserve k⟩

theorem Scope.signed_aim (h : Scope J K p) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z) (nz : U.2 ≠ 0)
    (permit : Can (signal J K p) a U.2) :
    Aim J K p a c U := by
  let P u := 0 < signal J K p u / U.2
  have retain : ∀ u ∈ keep (signal J K p) a, Approaches P u := by
    rintro u ⟨_,pu,nu⟩
    rcases nz.lt_or_gt with neg|pos
    · exact (nu (permit.2 neg)).mono fun _ r => div_pos_of_neg_of_neg r neg
    exact (pu (permit.1 pos)).mono fun _ r => div_pos r pos
  obtain ⟨s,cs,ok⟩ := exists_seq_forall_of_frequently (h.solve m n ne retain (U.1/U.2))
  let v i := (s i).2
  let u i := (s i).1
  have cv : Tendsto v atTop (𝓝 p) := cs.snd_nhds
  have cu : Tendsto u atTop (𝓝 a) := cs.fst_nhds
  obtain ⟨live,cz,_⟩ := (on_front m).near cv cu
  have nc := ((on_front n).near cv tendsto_const_nhds).1
  let ε i := alt J K (v i) (u i) * (signal J K p (u i) / U.2)
  have cy : Tendsto (fun i => signal J K p (u i)) atTop (𝓝 0) := by
    rw [← m.level]
    exact ((continuous_signal J K p).tendsto a).comp cu
  have ce : Tendsto ε atTop (𝓝 0) := by
    have cε := cz.mul (cy.div_const U.2)
    rw [zero_div,mul_zero] at cε
    exact cε
  refine ⟨v,u,fun _ => c,ε,fun _ => U,cv,cu,tendsto_const_nhds,ce,tendsto_const_nhds,?_⟩
  filter_upwards [live,nc,cv.eventually h.flat] with i lu lc flat
  obtain ⟨pos,e⟩ := ok i
  obtain ⟨slope,zero⟩ := equation_sound n flat lu lc e
  have eq : (proj J K (v i) (u i)).2 = ε i * U.2 := by
    change alt J K (v i) (u i) * signal J K (v i) (u i) = _
    rw [across_level flat]
    unfold ε
    rw [mul_assoc,div_mul_cancel₀ _ nz]
  refine ⟨mul_pos lu.pos pos,Prod.ext ?_ ?_⟩
  · change (proj J K (v i) (u i)).1 = (proj J K (v i) c).1 + ε i * U.1
    rw [sub_eq_iff_eq_add.mp slope,eq]
    congr 1
    field_simp
  · change (proj J K (v i) (u i)).2 = (proj J K (v i) c).2 + ε i * U.2
    rw [zero,zero_add,eq]

theorem Aim.swap (h : Aim J K p c a (-U)) : Aim J K p a c U := by
  obtain ⟨v,w,u,ε,G,cv,cw,cu,ce,cg,step⟩ := h
  refine ⟨v,u,w,ε,fun i => -G i,cv,cu,cw,ce,by simpa using cg.neg,?_⟩
  filter_upwards [step] with i e
  exact ⟨e.1,by rw [e.2,smul_neg,add_neg_cancel_right]⟩

def Allowed (g : ℝ → ℝ) (a c s : ℝ) :=
  (0 < s ∧ Far g a c) ∨ (s < 0 ∧ Far (-g) a c)

theorem Scope.available (h : Scope J K p) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z)
    (sign : Allowed (signal J K p) a c U.2) : Aim J K p a c U := by
  rcases sign with ⟨pos,pl|mn⟩|⟨neg,pl|mn⟩
  · exact h.signed_aim m n ne pos.ne' (pl.can pos)
  · apply Aim.swap
    have lo : (-U).2 < 0 := neg_neg_of_pos pos
    exact h.signed_aim n m ne.symm lo.ne (mn.can lo)
  · exact h.signed_aim m n ne neg.ne (((plus_neg _ _).mp pl).can neg)
  apply Aim.swap
  have hi : 0 < (-U).2 := neg_pos.mpr neg
  exact h.signed_aim n m ne.symm hi.ne' (((minus_neg _ _).mp mn).can hi)

theorem available (h : Chosen J K p t) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z)
    (sign : Allowed (signal J K p) a c U.2) : Aim J K p a c U :=
  (scope h).available m n ne sign

theorem signed_room (h : Chosen J K p t) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z)
    (sign : Allowed (signal J K p) a c U.2) : Room J K p a c U := by
  rcases sign with ⟨pos,f⟩|⟨neg,f⟩
  · filter_upwards [(continuous_snd.tendsto U).eventually (lt_mem_nhds pos)] with V hv
    exact available h m n ne (Or.inl ⟨hv,f⟩)
  filter_upwards [(continuous_snd.tendsto U).eventually (gt_mem_nhds neg)] with V hv
  exact available h m n ne (Or.inr ⟨hv,f⟩)

theorem full_room (h : Chosen J K p t) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z)
    (full : Full (signal J K p) a c) (nz : U.2 ≠ 0) : Room J K p a c U := by
  apply signed_room h m n ne
  exact nz.lt_or_gt.elim (fun l => Or.inr ⟨l,full.2⟩) (fun r => Or.inl ⟨r,full.1⟩)

end
end Tame.Chord

end
