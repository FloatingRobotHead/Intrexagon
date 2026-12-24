module

public import Intrexagon.RightPlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn PL
noncomputable section

def shiftedY (J : Camera) (K : Knot) (p t R ε i : ℝ) :=
  ordinate J K p i - ε * offset J K p t R i

def shifted (J : Camera) (K : Knot) (p t R ε i : ℝ) : Strip :=
  (alt J K p i,(proj J K p i).1,shiftedY J K p t R ε i)

variable {J : Camera} {K : Knot} {p t L R i j ε : ℝ} {m : Mode}

theorem Target.off_zero (h : Target J K p L t R) (mi : i ∈ Icc L R)
    (y : ordinate J K p i ≠ 0) : offset J K p t R i = 0 :=
  (h.off_fixed mi y).self_of_nhds

theorem Target.shift_near (h : Target J K p L t R) (mi : i ∈ Icc L R)
    (o : ε = 0 ∨ ordinate J K p i ≠ 0) :
    shifted J K p t R ε =ᶠ[𝓝 i] Chord.image J K p := by
  rcases o with rfl|ne
  · exact Eventually.of_forall fun j => by simp [shifted,Chord.image,shiftedY,ordinate]
  filter_upwards [h.off_fixed mi ne] with j e
  simp only [shifted,shiftedY,e,mul_zero,sub_zero,ordinate,Chord.image,Prod.mk.eta]

theorem Target.shift_left (h : Target J K p L t R) (v : Chosen J K p t) (l : i ≤ t) :
    shifted J K p t R ε i = Chord.image J K p i := by
  simp [shifted,shiftedY,h.offset_left v l,ordinate,Chord.image]

theorem Target.shift_cont (h : Target J K p L t R) (v : Chosen J K p t) (ε : ℝ) :
    ContinuousOn (shifted J K p t R ε) (Icc L R) := by
  have c := (h.track v).cont
  exact c.fst.prodMk (c.snd.fst.prodMk
    (c.snd.snd.sub (continuousOn_const.mul (h.offset_cont v))))

theorem OrderedSides.move_le (h : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (mi : i ∈ Icc L R) (mj : j ∈ Icc L R)
    (lt : ordinate J K p i < ordinate J K p j) :
    shiftedY J K p t R ε i < shiftedY J K p t R ε j := by
  unfold shiftedY
  rcases sig with ⟨rfl,_⟩|⟨rfl,less⟩|⟨rfl,more⟩
  · simpa using lt
  · have po := h.orientation (Or.inr (Or.inl ⟨rfl,less⟩) :
        MoveSign (signal J K p) t 1) mi
    rw [one_mul] at po
    rw [h.off_zero mj (po.trans_lt lt).ne',one_mul,one_mul,sub_zero]
    exact (sub_le_self _ (offset_nonneg _ _ _ _ _ _)).trans_lt lt
  have po := h.orientation (Or.inr (Or.inr ⟨rfl,more⟩) :
      MoveSign (signal J K p) t (-1)) mj
  rw [neg_one_mul,neg_nonneg] at po
  rw [h.off_zero mi (lt.trans_le po).ne,neg_one_mul,neg_one_mul,sub_neg_eq_add,sub_neg_eq_add,
    add_zero]
  exact lt.trans_le (le_add_of_nonneg_right (offset_nonneg _ _ _ _ _ _))

theorem OrderedSides.refines (h : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (mi : i ∈ Icc L R) (mj : j ∈ Icc L R)
    (eq : (shifted J K p t R ε i).2 = (shifted J K p t R ε j).2) :
    proj J K p i = proj J K p j := by
  have ey : shiftedY J K p t R ε i = shiftedY J K p t R ε j := congrArg Prod.snd eq
  refine Prod.ext ((Prod.mk.inj eq).1) ?_
  exact le_antisymm (not_lt.mp fun a => (h.move_le sig mj mi a).ne ey.symm)
    (not_lt.mp fun a => (h.move_le sig mi mj a).ne ey)

theorem OrderedSides.realize_shift (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (sig : MoveSign (signal J K p) t ε) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ EqOn (F ∘ Chord.image J K p) (shifted J K p t R ε) (Icc L R) := by
  have tk := h.track v
  refine prescribe_y (k := Chord.image J K p) (g := shiftedY J K p t R ε)
    isCompact_Icc ⟨t,h.lt.le,h.tr.le⟩ tk.cont (h.shift_cont v ε).snd.snd ?_
  intro i mi j mj z x
  change ordinate J K p i ≤ ordinate J K p j ↔ _
  constructor
  · intro u
    rcases u.eq_or_lt with e|l
    · have ij := tk.inj mi mj (Prod.ext z (Prod.ext x e))
      exact le_of_eq (congrArg _ ij)
    exact (h.move_le sig mi mj l).le
  exact fun a => not_lt.mp fun l => (h.move_le sig mj mi l).not_ge a

theorem OrderedSides.shift_track (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (sig : MoveSign (signal J K p) t ε) :
    Flow.Track (shifted J K p t R ε) L t R := by
  obtain ⟨F,_,e⟩ := h.realize_shift v sig
  exact ⟨h.lt,h.tr,h.shift_cont v _,fun _ mi _ mj a =>
    (h.track v).inj mi mj (F.injective ((e mi).trans (a.trans (e mj).symm)))⟩

theorem OrderedSides.no_wrong_zero (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) (nz : ε ≠ 0)
    (mi : i ∈ Icc L t) (mj : j ∈ Icc t R)
    (eq : (shifted J K p t R ε i).2 = (shifted J K p t R ε j).2)
    (z : ordinate J K p j = 0) : alt J K p i ≤ alt J K p j := by
  by_contra! bad
  have orig := h.refines sig ((h.track v).left mi) ((h.track v).right mj) eq
  have pos := h.clear_offset v fail sig nz mi mj orig z bad
  have e : shiftedY J K p t R ε i = shiftedY J K p t R ε j := congrArg Prod.snd eq
  have y : ordinate J K p i = ordinate J K p j := congrArg Prod.snd orig
  rw [shiftedY,shiftedY,y,h.offset_left v mi.2,mul_zero,sub_right_inj] at e
  exact (mul_ne_zero nz pos.ne') e.symm

theorem OrderedSides.ordered_shift (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) :
    OrderedAt (shifted J K p t R ε '' Icc L t) (shifted J K p t R ε '' Icc t R)
      (shifted J K p t R ε t).2 := by
  rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩ ie je
  have tk := h.track v
  have tm : t ∈ Icc L R := ⟨h.lt.le,h.tr.le⟩
  have zl : alt J K p i ≤ alt J K p t := by
    rcases mi.2.eq_or_lt with rfl|l
    · exact le_rfl
    exact (h.left _ ⟨mi.1,l⟩ (h.refines sig (tk.left mi) tm ie)).le
  change alt J K p i ≤ alt J K p j
  apply zl.trans
  have e := h.refines sig (tk.right mj) tm je
  rcases mj.1.eq_or_lt with rfl|l
  · exact le_rfl
  rcases h.right j ⟨l,mj.2⟩ e with up|low
  · exact up.le
  have ne : ε ≠ 0 := by
    rcases sig with ⟨_,u⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact (low.2.2 u).elim
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  exact h.no_wrong_zero v fail sig ne (right_mem_Icc.mpr h.lt.le) mj je.symm
    (by rw [ordinate,e,on_proj v.mark])

theorem OrderedSides.shift_fault (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) {w : Flow.Times}
    (a : w ∈ faults (shifted J K p t R ε) L t R) :
    w ∈ errors J K p L t R ∧
    ∀ᶠ u in 𝓝 w, shifted J K p t R ε u.1 = Chord.image J K p u.1 ∧
      shifted J K p t R ε u.2 = Chord.image J K p u.2 := by
  have mi := Ico_subset_Icc_self a.1.1
  have mj := Ioc_subset_Icc_self a.1.2
  have li := (h.track v).left mi
  have rj := (h.track v).right mj
  have eq := h.refines sig li rj a.2.1
  have on : ε = 0 ∨ ordinate J K p w.2 ≠ 0 :=
    or_iff_not_imp_left.mpr fun nz z => a.2.2.not_ge (h.no_wrong_zero v fail sig nz mi mj a.2.1 z)
  have same : ordinate J K p w.1 = ordinate J K p w.2 := congrArg Prod.snd eq
  exact ⟨⟨a.1,eq,a.2.2⟩,(h.shift_near li (by rwa [same])).prod_nhds (h.shift_near rj on)⟩

theorem OrderedSides.shift_misses (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) (sp : Split J K p)
    (dust : Dust J K p m) :
    Misses (shifted J K p t R ε) L t R := by
  intro S c inc x xs a
  have sub : S ⊆ insert (t,t) (errors J K p L t R) :=
    fun _ u => (inc u).imp_right fun z => (h.shift_fault v fail sig z).1
  obtain ⟨all,n,miss⟩ := h.missing_rays v fail sp dust _ c sub _ xs (h.shift_fault v fail sig a).1
  refine ⟨n,?_⟩
  intro y ys hit
  have ok := all ys
  have w := (inc ys).resolve_left (show y ≠ (t,t) from
    fun e => ok.1.1.2.ne (congrArg Prod.fst e))
  apply miss ys
  apply mem_closure_iff_frequently.mpr
  apply ((mem_closure_iff_frequently.mp hit).and_eventually (h.shift_fault v fail sig w).2).mono
  rintro u ⟨⟨b,pos,eq⟩,l,r⟩
  exact ⟨b,pos,by rw [← l,← r]; exact eq⟩

end
end Tame.Level

end
