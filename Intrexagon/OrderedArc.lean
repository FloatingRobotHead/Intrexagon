module

public import Intrexagon.CenterRoof

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Metric Turn PL
noncomputable section

def EitherOrder (k : ℝ → Strip) (P Q : Set ℝ) : Prop :=
  WholeBefore k P Q ∨ WholeBefore k Q P

def ThreeOrder (k : ℝ → Strip) (L l u R : ℝ) : Prop :=
  ∃ P Q : Set ℝ, IsCompact P ∧ IsCompact Q ∧ P ∪ Q = Icc L l ∪ Icc u R ∧ Disjoint P Q ∧
    WholeBefore k P (Icc l u) ∧ WholeBefore k (Icc l u) Q ∧ WholeBefore k P Q

structure FourOrder (k : ℝ → Strip) (L l t u R : ℝ) : Prop where
  halves : WholeBefore k (Icc L t) (Icc t R)
  left : EitherOrder k (Icc L l) (Icc l t)
  right : EitherOrder k (Icc t u) (Icc u R)

def CutOrder (k : ℝ → Strip) (L l t u R : ℝ) : Prop :=
  ThreeOrder k L l u R ∨ FourOrder k L l t u R

theorem EitherOrder.three {k : ℝ → Strip} {L l u R : ℝ}
    (h : EitherOrder k (Icc l u) (Icc L l ∪ Icc u R)) : ThreeOrder k L l u R := by
  have c : IsCompact (Icc L l ∪ Icc u R) := isCompact_Icc.union isCompact_Icc
  rcases h with h|h
  · exact ⟨∅,_,isCompact_empty,c,empty_union _,by simp,
      fun _ a => a.elim,h,fun _ a => a.elim⟩
  exact ⟨_,∅,c,isCompact_empty,union_empty _,by simp,
    h,fun _ _ _ a => a.elim,fun _ _ _ a => a.elim⟩

def CanOrder (k : ℝ → Strip) (L t R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ l ∈ Ioo (t-δ) t, ∃ u ∈ Ioo t (t+δ),
    ∃ M : Strip ≃ₜ Strip, Made M ∧ Small M δ ∧ CutOrder (M ∘ k) L l t u R

variable {G : Space ≃ₜ Strip} {K : Knot} {L l t u R : ℝ}
  {k : ℝ → Strip} {s r : ℝ} {F : Strip ≃ₜ Strip}

theorem ThreeOrder.scale (h : ThreeOrder k L l u R)
    (box : ScaleBox F (k t) s r) :
    ∃ P Q, Division (F ∘ k) L l u R P Q := by
  obtain ⟨P,Q,cp,cq,cover,gap,x,y,z⟩ := h
  exact ⟨P,Q,cp,cq,cover,gap,box.before x,box.before y,box.before z⟩

theorem FourOrder.scale (h : FourOrder k L l t u R)
    (box : ScaleBox F (k t) s r) (lt : l < t) (tu : t < u) :
    Paired (F ∘ k) L l t u R :=
  ⟨lt,tu,box.zero,box.before h.halves,h.left.imp box.before box.before,
    h.right.imp box.before box.before⟩

theorem Paired.enclosure (q : Paired k L l t u R) (w : Window k L l u R)
    (c : Continuous k) (inj : InjOn k (Icc L R)) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧
      Encloses (Chunk k (Icc L l)) (Chunk k (Icc l u)) (Chunk k (Icc u R)) H := by
  obtain ⟨H,r,h,four⟩ := q.level w c inj
  obtain ⟨J,j,e⟩ := four.enclosure (h.window w) (H.continuous.comp c)
  have mem (p : Strip) (P : Set ℝ) : H p ∈ Chunk (H ∘ k) P ↔ p ∈ Chunk k P := by
    rw [Chunk.mem,Chunk.mem,h.closed]
    simp only [mem_image,Function.comp_apply,H.injective.eq_iff]
  refine ⟨H.trans J,h.toRising.made.trans j,?_,?_,?_,?_,?_⟩
  · exact fun p v => (h.closed _).mp (e.size _ v)
  · exact fun p v => e.closed _ ((mem p _).mpr v)
  · intro p hp miss
    apply e.open_mid _ ((mem p _).mpr hp)
    rw [mem_union,mem,mem]
    exact miss
  · intro p hp miss
    apply e.outside
    · exact Or.imp (mem p _).mpr (mem p _).mpr hp
    exact mt (mem p _).mp miss
  · intro p hp
    apply e.boundary
    exact Or.imp (mem p _).mpr (mem p _).mpr hp

theorem LocalArc.box (a : LocalArc G K L t R)
    (ordered : CanOrder (trace G K) L t R) : View.BoxAt K t := by
  intro ε p
  obtain ⟨s,r,δ,pos,ok⟩ := a.cylinder p
  obtain ⟨l,hl,u,hu,M,m,sm,cuts⟩ := ordered δ pos
  obtain ⟨F,box,near,w⟩ := ok l hl u hu M sm
  let J := (G.trans M).trans F
  have appr : Made J := (a.chart.trans m).trans box.appr
  have win : Window (trace J K) L l u R := w
  have enc : ∃ H : Strip ≃ₜ Strip, Made H ∧
      (∀ y, ‖H (J y)‖ ≤ 1 → ‖J y‖ ≤ 1) ∧
      ∀ i ∈ Ico l (l+1),
        (‖H (J (K.curve i))‖ < 1 ↔ l < i ∧ i < u) ∧
        (‖H (J (K.curve i))‖ ≤ 1 ↔ i ≤ u) := by
    rcases cuts with d|d
    · obtain ⟨P,Q,v⟩ := d.scale (t := t) box
      have div : Division (trace J K) L l u R P Q := v
      exact div.cube_passages win
    have f : Paired (trace J K) L l t u R := d.scale box hl.2 hu.1
    exact win.cube_passages rfl (f.enclosure win (trace_cont J K) (trace_inj J K win.len))
  obtain ⟨H,h,size,hit⟩ := enc
  exact ⟨J.trans H,l,u,appr.trans h,hl.2,hu.1,by linarith [win.la,win.len,win.br],
    fun y hy => near y (size y hy),hit⟩

end
end Tame.Stack

end
