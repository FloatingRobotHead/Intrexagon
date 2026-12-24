module

public import Intrexagon.PatchAnnuli

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

abbrev Times := ℝ × ℝ

def faults (k : ℝ → Strip) (L t R : ℝ) : Set Times :=
  {w | w ∈ Ico L t ×ˢ Ioc t R ∧ (k w.1).2 = (k w.2).2 ∧ (k w.2).1 < (k w.1).1}

def aiming (k : ℝ → Strip) (n : Z) : Set Times :=
  {w | ∃ a : ℝ, 0 < a ∧ (k w.2).2 = (k w.1).2 + a • n}

def Misses (k : ℝ → Strip) (L t R : ℝ) :=
  ∀ S, IsPreconnected S → S ⊆ insert (t,t) (faults k L t R) →
    ∀ w ∈ S, w ∈ faults k L t R → ∃ n : Dir, S ⊆ (closure (aiming k n.val))ᶜ

structure Track (k : ℝ → Strip) (L t R : ℝ) : Prop where
  lt : L < t
  tr : t < R
  cont : ContinuousOn k (Icc L R)
  inj : InjOn k (Icc L R)

variable {k : ℝ → Strip} {L t R : ℝ}

theorem Track.left (h : Track k L t R) : Icc L t ⊆ Icc L R :=
  Icc_subset_Icc_right h.tr.le

theorem Track.right (h : Track k L t R) : Icc t R ⊆ Icc L R :=
  Icc_subset_Icc_left h.lt.le

theorem Track.meet (h : Track k L t R) :
    MeetAt (k '' Icc L t) (k '' Icc t R) (k t).2 := by
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
  have ji := h.inj (h.right hj) (h.left hi) e
  exact congrArg (fun x => (k x).2) (hi.2.antisymm (hj.1.trans_eq ji))

private theorem reverse_pair {D : Set Times} {F : Times → Pair}
    (cp : IsCompact D) (cf : ContinuousOn F D) (hi : InjOn F D) (ne : D.Nonempty) :
    ∃ g : Pair → Times, ContinuousOn g (F '' D) ∧ LeftInvOn g F D := by
  let : Nonempty D := ne.to_subtype
  let : CompactSpace D := isCompact_iff_compactSpace.mp cp
  let G : D → Pair := fun p => F p.val
  have inj : Injective G := fun p q e => Subtype.ext (hi p.property q.property e)
  have cg : Continuous G := continuousOn_iff_continuous_domRestrict.mp cf
  let j := invFun G
  have cj : ContinuousOn j (F '' D) := by
    apply (cg.isClosedEmbedding inj).isEmbedding.continuousOn_iff.mpr
    apply continuous_id.continuousOn.congr
    rintro _ ⟨p,hp,rfl⟩
    exact congrArg G (leftInverse_invFun inj (⟨p,hp⟩ : D))
  exact ⟨fun x => (j x).val,continuous_subtype_val.comp_continuousOn cj,
    fun {p} hp => congrArg Subtype.val (leftInverse_invFun inj (⟨p,hp⟩ : D))⟩

theorem Track.noRay (h : Track k L t R)
    (order : OrderedAt (k '' Icc L t) (k '' Icc t R) (k t).2)
    (s : Misses k L t R) : NoRay (k '' Icc L t) (k '' Icc t R) := by
  let A := k '' Icc L t
  let B := k '' Icc t R
  let D := Icc L t ×ˢ Icc t R
  let F : Times → Pair := Prod.map k k
  have cp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have cf : ContinuousOn F D := (h.cont.mono h.left).prodMap (h.cont.mono h.right)
  have inj : InjOn F D := by
    intro i mi j mj e
    exact Prod.ext (h.inj (h.left mi.1) (h.left mj.1) (congrArg Prod.fst e))
      (h.inj (h.right mi.2) (h.right mj.2) (congrArg Prod.snd e))
  have tt : (t,t) ∈ D := ⟨⟨h.lt.le,le_rfl⟩,⟨le_rfl,h.tr.le⟩⟩
  obtain ⟨g,cg,inv⟩ := reverse_pair cp cf inj ⟨_,tt⟩
  have rect : A ×ˢ B ⊆ F '' D := by
    rintro ⟨_,_⟩ ⟨⟨i,mi,rfl⟩,⟨j,mj,rfl⟩⟩
    exact ⟨(i,j),⟨mi,mj⟩,rfl⟩
  have sub : closure (bad A B) ⊆ F '' D :=
    closure_minimal (fun _ b => rect b.1) (cp.image_of_continuousOn cf).isClosed
  have weak : closure (bad A B) ⊆
      {x : Pair | x.1.2 = x.2.2} ∩ {x : Pair | x.2.1 ≤ x.1.1} :=
    closure_minimal (fun _ b => ⟨b.2.1,b.2.2.le⟩)
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  have strict (w : Times) (m : w ∈ D) (e : (k w.1).2 = (k w.2).2)
      (l : (k w.2).1 < (k w.1).1) : w ∈ faults k L t R := by
    have a : (k w.1).2 ≠ (k t).2 :=
      fun z => l.not_ge (order _ (mem_image_of_mem _ m.1) _ (mem_image_of_mem _ m.2)
        z (e.symm.trans z))
    exact ⟨⟨⟨m.1.1,m.1.2.lt_of_ne (fun r => a (r ▸ rfl))⟩,
      ⟨m.2.1.lt_of_ne (fun r => a (e.trans (by rw [r]))),m.2.2⟩⟩,e,l⟩
  intro x hx
  let C := connectedComponentIn (closure (bad A B)) x
  have sc : C ⊆ closure (bad A B) := connectedComponentIn_subset _ _
  have ec : IsPreconnected (g '' C) :=
    isPreconnected_connectedComponentIn.image _ (cg.mono (sc.trans sub))
  have incl : g '' C ⊆ insert (t,t) (faults k L t R) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨w,m,rfl⟩ := sub (sc hy)
    rw [inv m]
    obtain ⟨a,b⟩ := weak (sc hy)
    change (k w.2).1 ≤ (k w.1).1 at b
    rcases b.eq_or_lt with eq|l
    · have q : w.1 = w.2 :=
        h.inj (h.left m.1) (h.right m.2) (Prod.ext eq.symm a)
      have wt := m.1.2.antisymm (m.2.1.trans_eq q.symm)
      exact Or.inl (Prod.ext wt (q.symm.trans wt))
    exact Or.inr (strict w m a l)
  have mx : g x ∈ faults k L t R := by
    obtain ⟨w,m,rfl⟩ := rect hx.1
    rw [inv m]
    exact strict w m hx.2.1 hx.2.2
  obtain ⟨n,away⟩ := s _ ec incl _ (mem_image_of_mem g
    (mem_connectedComponentIn (subset_closure hx))) mx
  refine ⟨n,?_⟩
  have bound : closure (along A B n.val) ⊆ F '' (D ∩ closure (aiming k n.val)) := by
    apply closure_minimal _ ((cp.inter_right isClosed_closure).image_of_continuousOn
      (cf.mono inter_subset_left)).isClosed
    intro y hy
    obtain ⟨w,m,rfl⟩ := rect hy.1
    exact ⟨w,⟨m,subset_closure hy.2⟩,rfl⟩
  intro y hy hit
  obtain ⟨w,m,rfl⟩ := bound hit
  have no := away (mem_image_of_mem g hy)
  rw [inv m.1] at no
  exact no m.2

end
end Tame.Flow

end
