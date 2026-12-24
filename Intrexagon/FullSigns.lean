module

public import Intrexagon.DifferentLevels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {J : Camera} {K : Knot} {p a b c d t k : ℝ} {m : Mode}

theorem Bond.full_signs (f : Bond J K p a c) (h : OrdinaryFull J K p a c)
    : Full (level J K p k) a c := by
  constructor
  · by_contra n
    obtain ⟨u,w,ε,G,cu,cw,_,cg,r⟩ := h (0,1)
    have s := cu.eventually (not_frequently.mp (mt (near_plus f.low).mpr (not_or.mp n).1))
    have l := cw.eventually (not_frequently.mp (mt (near_minus f.high).mpr (not_or.mp n).2))
    have pos : ∀ᶠ i in atTop, 0 < (G i).2 := (continuous_snd.continuousAt.tendsto.comp cg).eventually (lt_mem_nhds one_pos)
    obtain ⟨i,⟨⟨⟨y,z⟩,g⟩,q,v⟩⟩ := (((s.and l).and pos).and r).exists
    have eq := congrArg Prod.snd v
    change (proj J K p (u i)).2 = (proj J K p (w i)).2 + ε i * (G i).2 at eq
    exact y ((le_of_not_gt z).trans_lt (show ordinate J K p (w i) < ordinate J K p (u i) by
      unfold ordinate; rw [eq]; exact lt_add_of_pos_right _ (mul_pos q g)))
  · simp only [Far,plus_neg,minus_neg]
    by_contra n
    obtain ⟨u,w,ε,G,cu,cw,_,cg,r⟩ := h (0,-1)
    have s := cu.eventually (not_frequently.mp (mt (near_minus f.low).mpr (not_or.mp n).1))
    have l := cw.eventually (not_frequently.mp (mt (near_plus f.high).mpr (not_or.mp n).2))
    have neg : ∀ᶠ i in atTop, (G i).2 < 0 := (continuous_snd.continuousAt.tendsto.comp cg).eventually (gt_mem_nhds (by norm_num : (-1:ℝ)<0))
    obtain ⟨i,⟨⟨⟨y,z⟩,g⟩,q,v⟩⟩ := (((s.and l).and neg).and r).exists
    have eq := congrArg Prod.snd v
    change (proj J K p (u i)).2 = (proj J K p (w i)).2 + ε i * (G i).2 at eq
    exact y ((show ordinate J K p (u i) < ordinate J K p (w i) by
      unfold ordinate; rw [eq]; exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg q g)).trans_le
        (le_of_not_gt z))

theorem CompletePair.signs (h : CompletePair J K p m a c) (f : Bond J K p a c)
    (e : ordinate J K p c = k) : Full (level J K p k) a c := by
  subst k
  exact h.elim (fun r => f.full_signs r) And.right

def Distinguished (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (k : ℝ) : Prop :=
  Signed m k ∧ (k = 0 ∨ k ∈ extrema (ordinate J K p))

theorem Distinguished.chosen (h : Distinguished J K p m k)
    (v : Regular J K p t m) (q : LevelChoices J K p m) (mi : b ∈ Ioo (p-1) p)
    (fb : front J K p b) (e : ordinate J K p b = k) : ∃ w, Chosen (layer J k) K p w := by
  rcases h.2 with rfl|x
  · rw [layer_zero]; exact ⟨t,v.v⟩
  exact q k h.1 x b mi fb e

theorem Bond.off_list (f : Bond J K p a c) (s : UseLevel J K p m)
    (nd : ¬ Distinguished J K p m (ordinate J K p c))
    (ord : m = .plane → OrdinaryFull J K p a c) : OrdinaryFull J K p a c := by
  cases m with
  | plane => exact ord rfl
  | straight =>
    by_contra n
    exact nd ⟨Or.inr rfl,Or.inr (weak_extreme (s rfl).1 (s rfl).2
      f.low f.high f.same f.lt.ne n)⟩

theorem nondist_zero (h : ¬ Distinguished J K p m k) : k ≠ 0 :=
  fun z => h ⟨Or.inl z,Or.inl z⟩

theorem StraddleB.off_list (bact : StraddleB J K p m b d) (s : UseLevel J K p m)
    (nd : ¬ Distinguished J K p m (ordinate J K p b)) : OrdinaryFull J K p d b := by
  apply bact.bond.off_list s nd
  rintro rfl
  exact bact.ordinary (nondist_zero nd)

end
end Tame.Level

end
