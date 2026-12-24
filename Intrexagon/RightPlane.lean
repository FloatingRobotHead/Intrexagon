module

public import Intrexagon.FaultComponents
public import Intrexagon.UpwardDistance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn
noncomputable section

def zx (J : Camera) (K : Knot) (p i : ℝ) : Z := (alt J K p i,(proj J K p i).1)

def zeroTail (J : Camera) (K : Knot) (p t : ℝ) : Set ℝ :=
  Ici t ∩ {j | signal J K p j = 0}

def bases (J : Camera) (K : Knot) (p t R : ℝ) :=
  zx J K p '' (Icc t R ∩ frontier (zeroTail J K p t))

def offset (J : Camera) (K : Knot) (p t R : ℝ) : ℝ → ℝ := by
  classical
  exact (zeroTail J K p t).piecewise (fun i => depth (bases J K p t R) (zx J K p i)) (fun _ => 0)

variable {J : Camera} {K : Knot} {p t L R i j : ℝ} {m : Mode}

theorem closed_tail (J : Camera) (K : Knot) (p t : ℝ) : IsClosed (zeroTail J K p t) := by
  have c : Continuous (signal J K p) :=
    J.Y.continuous.comp (K.continuous.sub continuous_const)
  exact isClosed_Ici.inter (isClosed_eq c continuous_const)

theorem to_tail (h : i ∈ frontier (zeroTail J K p t)) : i ∈ zeroTail J K p t :=
  ((closed_tail _ _ _ _).closure_eq ▸ frontier_subset_closure h : i ∈ zeroTail J K p t)

theorem frontier_character (h : i ∈ frontier (zeroTail J K p t)) :
    i = t ∨ ¬ Flat (signal J K p) i := by
  rcases (show t ≤ i from (to_tail h).1).eq_or_lt with e|lt
  · exact Or.inl e.symm
  right
  intro flat
  exact h.2 (mem_interior_iff_mem_nhds.mpr
    (inter_mem (Ici_mem_nhds lt) (show {j | signal J K p j = 0} ∈ 𝓝 i from flat)))

theorem Chosen.center_tail (v : Chosen J K p t) :
    t ∈ frontier (zeroTail J K p t) := by
  refine ⟨subset_closure ⟨self_mem_Ici,v.mark.level⟩,?_⟩
  intro a
  have r : t ∈ interior (Ici t) := interior_mono
    (show zeroTail J K p t ⊆ Ici t from inter_subset_left) a
  simp at r

theorem Chosen.center_base (v : Chosen J K p t) (tr : t ≤ R) :
    zx J K p t ∈ bases J K p t R :=
  mem_image_of_mem _ ⟨⟨le_rfl,tr⟩,v.center_tail⟩

theorem Target.zx_cont (h : Target J K p L t R) (v : Chosen J K p t) :
    ContinuousOn (zx J K p) (Icc L R) := by
  have c := (h.track v).cont
  exact c.fst.prodMk c.snd.fst

theorem Target.bases_compact (h : Target J K p L t R) (v : Chosen J K p t) :
    IsCompact (bases J K p t R) :=
  (isCompact_Icc.inter_right isClosed_frontier).image_of_continuousOn
    ((h.zx_cont v).mono (inter_subset_left.trans (h.track v).right))

theorem offset_zero (e : i ∉ zeroTail J K p t) : offset J K p t R i = 0 := by
  classical
  exact piecewise_eq_of_notMem _ _ _ e

theorem offset_at (e : i ∈ zeroTail J K p t) :
    offset J K p t R i = depth (bases J K p t R) (zx J K p i) := by
  classical
  exact piecewise_eq_of_mem _ _ _ e

theorem offset_nonneg (J : Camera) (K : Knot) (p t R i : ℝ) :
    0 ≤ offset J K p t R i := by
  by_cases a : i ∈ zeroTail J K p t
  · rw [offset_at a]
    exact depth_nn _ _
  exact (offset_zero a).ge

theorem Target.offset_left (h : Target J K p L t R) (v : Chosen J K p t) (l : i ≤ t) :
    offset J K p t R i = 0 := by
  rcases l.eq_or_lt with rfl|a
  · rw [offset_at (to_tail v.center_tail)]
    exact depth_zero (v.center_base h.tr.le)
  exact offset_zero (fun b => a.not_ge b.1)

theorem Target.offset_cont (h : Target J K p L t R) (v : Chosen J K p t) :
    ContinuousOn (offset J K p t R) (Icc L R) := by
  classical
  apply ContinuousOn.piecewise _ (((depth_cont _).comp_continuousOn
    (h.zx_cont v)).mono inter_subset_left) continuousOn_const
  rintro a ⟨m,e⟩
  exact depth_zero (mem_image_of_mem _ ⟨⟨(to_tail e).1,m.2⟩,e⟩)

theorem Target.off_fixed (h : Target J K p L t R) (im : i ∈ Icc L R)
    (ne : ordinate J K p i ≠ 0) : ∀ᶠ a in 𝓝 i, offset J K p t R a = 0 := by
  have out : i ∉ zeroTail J K p t := by
    intro m
    exact ne ((h.live _ im).level_iff.mp (by rw [level_zero]; exact m.2))
  filter_upwards [(closed_tail J K p t).isOpen_compl.mem_nhds out] with a ha
  exact offset_zero ha

theorem OrderedSides.strict_offset (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (a : i ∈ zeroTail J K p t) (b : j ∈ zeroTail J K p t)
    (x : (proj J K p i).1 = (proj J K p j).1)
    (z : alt J K p i < alt J K p j) (pos : 0 < offset J K p t R j) :
    offset J K p t R j < offset J K p t R i := by
  rw [offset_at b] at pos ⊢
  rw [offset_at a]
  exact depth_strict ⟨_,v.center_base h.tr.le⟩ x z pos

def MoveSign (g : ℝ → ℝ) (t ε : ℝ) :=
  (ε = 0 ∧ t ∈ bothSet g) ∨ (ε = 1 ∧ ¬ Minus g t) ∨ (ε = -1 ∧ ¬ Plus g t)

variable {ε : ℝ}

theorem Chosen.move_sign (v : Chosen J K p t) : ∃ ε, MoveSign (signal J K p) t ε := by
  by_cases minus : Minus (signal J K p) t
  · by_cases plus : Plus (signal J K p) t
    · exact ⟨0,Or.inl ⟨rfl,v.mark.level,plus,minus⟩⟩
    exact ⟨-1,Or.inr (Or.inr ⟨rfl,plus⟩)⟩
  exact ⟨1,Or.inr (Or.inl ⟨rfl,minus⟩)⟩

theorem OrderedSides.clean_sign (h : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (mi : i ∈ Icc L R) :
    0 ≤ ε * signal J K p i := by
  rcases sig with ⟨rfl,_⟩|⟨rfl,miss⟩|⟨rfl,miss⟩
  · simp
  · rw [one_mul]
    exact not_lt.mp fun bad => miss ((h.share i mi).2 (frequently_iff.mpr fun m => ⟨i,mem_of_mem_nhds m,bad⟩))
  rw [neg_one_mul,neg_nonneg]
  exact not_lt.mp fun bad => miss ((h.share i mi).1
    (frequently_iff.mpr fun m => ⟨i,mem_of_mem_nhds m,bad⟩))

theorem OrderedSides.orientation (h : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (mi : i ∈ Icc L R) :
    0 ≤ ε * ordinate J K p i := by
  change 0 ≤ ε * (alt J K p i * signal J K p i)
  rw [mul_left_comm]
  exact mul_nonneg (h.live _ mi).pos.le (h.clean_sign sig mi)

private theorem initial_nonneg {g : ℝ → ℝ} (gap : NonflatGap g i j)
    (pos : ∀ u ∈ Ioo i j, 0 ≤ g u) : Initial g i j := by
  refine ⟨gap,?_⟩
  rintro r ⟨_,rj⟩ ⟨u,⟨iu,ur⟩,n⟩
  exact ⟨u,⟨iu,ur⟩,(pos _ ⟨iu,ur.trans_le rj⟩).lt_of_ne n.symm⟩

theorem OrderedSides.edge_active (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) (ne : ε ≠ 0)
    (mi : i ∈ Ico L t) (mj : j ∈ Ioc t R) (nf : ¬ Flat (signal J K p) j) :
    Active (signal J K p) i j := by
  have gap := v.cross_gap fail mi.2 mj.1 0
  rw [level_zero] at gap
  have sh := h.share j ⟨h.lt.le.trans mj.1.le,mj.2⟩
  have pos (u : ℝ) (hu : u ∈ Ioo i j) :=
    h.clean_sign sig (show u ∈ Icc L R from ⟨mi.1.trans hu.1.le,hu.2.le.trans mj.2⟩)
  rcases sig with ⟨z,_⟩|⟨rfl,no⟩|⟨rfl,no⟩
  · exact (ne z).elim
  · have pj : Plus (signal J K p) j :=
      by_contra fun a => nf (flat_iff.mpr ⟨a,mt sh.2 no⟩)
    exact Or.inl ⟨initial_nonneg gap (by simpa using pos),Or.inl pj⟩
  have mj' : Minus (signal J K p) j :=
    by_contra fun a => nf (flat_iff.mpr ⟨mt sh.1 no,a⟩)
  exact Or.inr ⟨initial_nonneg (by simpa [NonflatGap] using gap) (by simpa using pos),
    Or.inl ((plus_neg _ _).mpr mj')⟩

theorem at_ordinate_zero (hi : front J K p i) :
    ordinate J K p i = 0 ↔ signal J K p i = 0 := by
  rw [← level_zero]
  exact hi.level_iff.symm

theorem OrderedSides.base_clear (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) (ne : ε ≠ 0)
    (mi : i ∈ Icc L t) (mj : j ∈ Icc t R) (b : j ∈ frontier (zeroTail J K p t))
    (e : proj J K p i = proj J K p j) : alt J K p i ≤ alt J K p j := by
  rcases frontier_character b with rfl|nf
  · rcases mi.2.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (h.left i ⟨mi.1,lt⟩ e).le
  rcases mj.1.eq_or_lt with rfl|tj
  · rcases mi.2.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (h.left i ⟨mi.1,lt⟩ e).le
  rcases mi.2.eq_or_lt with rfl|it
  · rcases h.right j ⟨tj,mj.2⟩ e.symm with good|bad
    · exact good.le
    exact (nf bad.2.1).elim
  by_contra! bad
  have f := h.live _ ((h.track v).right mj)
  have z := (at_ordinate_zero f).mpr (to_tail b).2
  have bnd : Bond J K p j i := ⟨f,h.live _ ((h.track v).left mi),e.symm,bad⟩
  apply h.noB i ⟨mi.1,it⟩ j ⟨tj,mj.2⟩
  apply bnd.act (bnd.on.symm.trans z) (Or.inl rfl)
  rw [level_zero]
  exact h.edge_active v fail sig ne ⟨mi.1,it⟩ ⟨tj,mj.2⟩ nf

theorem OrderedSides.clear_offset (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) (ne : ε ≠ 0)
    (mi : i ∈ Icc L t) (mj : j ∈ Icc t R)
    (e : proj J K p i = proj J K p j) (z : ordinate J K p j = 0)
    (bad : alt J K p j < alt J K p i) : 0 < offset J K p t R j := by
  have f := h.live _ ((h.track v).right mj)
  have mem : j ∈ zeroTail J K p t := ⟨mj.1,(at_ordinate_zero f).mp z⟩
  rw [offset_at mem,depth_pos (h.bases_compact v) ⟨_,v.center_base h.tr.le⟩]
  rintro ⟨q,⟨u,⟨mu,bu⟩,rfl⟩,ht,xx⟩
  have eu : proj J K p i = proj J K p u := by
    rw [e]
    exact Prod.ext xx.symm (z.trans ((at_ordinate_zero (h.live _ ((h.track v).right mu))).mpr
      (to_tail bu).2).symm)
  exact bad.not_ge ((h.base_clear v fail sig ne mi mu bu eu).trans ht)

end
end Tame.Level

end
