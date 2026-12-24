module

public import Intrexagon.MissedDirection
public import Intrexagon.CleanPlane

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Flow Turn Stack

def visits (f : ℝ → Strip) (I : Set ℝ) (u : Z) := {s ∈ I | (f s).2 = u}

theorem visits_sparse {f : ℝ → Strip} {I : Set ℝ} {u : Z} (a : Thin f I u) : IsTotallyDisconnected (visits f I u) := by
  intro V w b i y j z
  have l (s t) (p : s ∈ V) (q : t ∈ V) : ¬ s < t := by
    intro lt
    obtain ⟨v,m,e⟩ := a _ (w p).1 _ (w q).1 lt (w p).2 (w q).2
    exact e (w (b.Icc_subset p q (Ioo_subset_Icc_self m))).2
  exact le_antisymm (not_lt.mp (l _ _ z y)) (not_lt.mp (l _ _ y z))

end Tame.Clear

namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn
noncomputable section

variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode} {x : Flow.Times} {S : Set Flow.Times}

def Dust (J : Camera) (K : Knot) (p : ℝ) (m : Mode) := m = .plane → Graph.CleanPlane J K p

theorem Target.misses_away (h : Target J K p L t R)
    (hi : Flow.Track (Chord.image J K p) L t R) (sp : Split J K p)
    (dust : Graph.SparsePlane J K p) (miss : Missing (StraddleB J K p .plane) L t R)
    {B : Set Z} (cl : IsClosed B) (center : proj J K p t ∈ B)
    (off : ∀ i ∈ Icc L R, proj J K p i ∉ B → ordinate J K p i ≠ 0)
    (c : IsPreconnected S) (inc : S ⊆ insert (t,t) (errors J K p L t R))
    (xs : x ∈ S) (nz : proj J K p x.1 ∉ B) :
    S.Subsingleton ∧ ∃ n : Dir, S ⊆ (closure (aiming (Chord.image J K p) n.val))ᶜ := by
  let f (w : Flow.Times) := proj J K p w.1
  have info (w : Flow.Times) (ws : w ∈ S) :
      w.1 ∈ Icc L R ∧ w.2 ∈ Icc L R ∧ proj J K p w.1 = proj J K p w.2 := by
    rcases inc ws with rfl|b
    · exact ⟨⟨h.lt.le,h.tr.le⟩,⟨h.lt.le,h.tr.le⟩,rfl⟩
    exact ⟨hi.left (Ico_subset_Icc_self b.1.1),hi.right (Ioc_subset_Icc_self b.1.2),b.2.1⟩
  have bad (w : Flow.Times) (ws : w ∈ S) (n : f w ∉ B) :
      Bond J K p w.2 w.1 ∧ ¬ OrdinaryFull J K p w.2 w.1 := by
    rcases inc ws with rfl|b
    · exact (n center).elim
    have e := h.bond b
    exact ⟨e,fun z => miss _ b.1.1 _ b.1.2 (e.ordinary (off _ (info _ ws).1 n) z)⟩
  have cf : ContinuousOn f S := hi.cont.snd.comp continuous_fst.continuousOn
    (fun _ e => (info _ e).1)
  have sub : f '' S ⊆ B ∪ Graph.weak J K p (Graph.ordinary J K p) := by
    rintro _ ⟨w,ws,rfl⟩
    by_cases e : f w ∈ B
    · exact Or.inl e
    obtain ⟨b,m⟩ := bad _ ws e
    exact Or.inr ⟨w.2,show ordinate J K p w.2 ≠ 0 from fun z =>
      off _ (info _ ws).1 e (b.on.symm.trans z),w.1,b,m,b.same⟩
  have one := Graph.Thin.isolated dust cl (c.image f cf) sub (mem_image_of_mem f xs) nz
  have thin := Clear.visits_sparse (sp.thin h.short h.live (f x))
  have first : (Prod.fst '' S).Subsingleton := by
    refine thin _ ?_ (c.image Prod.fst continuous_fst.continuousOn)
    rintro _ ⟨w,ws,rfl⟩
    exact ⟨(info _ ws).1,one (mem_image_of_mem f ws) (mem_image_of_mem f xs)⟩
  have second : (Prod.snd '' S).Subsingleton := by
    refine thin _ ?_ (c.image Prod.snd continuous_snd.continuousOn)
    rintro _ ⟨w,ws,rfl⟩
    exact ⟨(info _ ws).2.1,(info _ ws).2.2.symm.trans (one (mem_image_of_mem f ws) (mem_image_of_mem f xs))⟩
  obtain ⟨b,m⟩ := bad _ xs nz
  obtain ⟨v,u⟩ := b.missing m
  have single : S.Subsingleton := fun _ a _ b => Prod.ext (first (mem_image_of_mem _ a) (mem_image_of_mem _ b))
    (second (mem_image_of_mem _ a) (mem_image_of_mem _ b))
  exact ⟨single,v,fun y my => (single xs my) ▸ u⟩

theorem OrderedSides.missing_rays (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sp : Split J K p) (dust : Dust J K p m) :
    ∀ S, IsPreconnected S → S ⊆ insert (t,t) (errors J K p L t R) →
      ∀ x ∈ S, x ∈ errors J K p L t R → S ⊆ errors J K p L t R ∧
        ∃ n : Dir, S ⊆ (closure (aiming (Chord.image J K p) n.val))ᶜ := by
  intro S c inc x xs a
  by_cases z : ∀ y ∈ S, ordinate J K p y.1 = 0
  · exact ⟨h.no_diagonal v fail c inc z xs a,h.signed_direction v fail c inc z (Or.inl rfl) xs a⟩
  push Not at z
  obtain ⟨y,ys,ny⟩ := z
  by_cases s : m = .straight
  · have sg : Signed m (ordinate J K p y.1) := Or.inr s
    have lev := h.pinned v fail c inc ys rfl sg ny
    exact ⟨h.no_diagonal v fail c inc lev xs a,h.signed_direction v fail c inc lev sg xs a⟩
  have plane : m = .plane := by cases m <;> simp_all only [not_true_eq_false]
  subst m
  obtain ⟨one,ray⟩ := h.toTarget.misses_away (h.track v) sp (dust rfl).sparse h.noB
    (B := {u | u.2 = 0}) (isClosed_eq continuous_snd continuous_const)
    (show (proj J K p t).2 = 0 by rw [on_proj v.mark]) (fun _ _ n => n) c inc ys ny
  exact ⟨fun _ ws => (one xs ws) ▸ a,ray⟩

end
end Tame.Level

end
