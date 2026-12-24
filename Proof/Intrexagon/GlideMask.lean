module

public import Intrexagon.GlideGerms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {M N : Strip ≃ₜ Strip} {u v : Z}

theorem reject_aim {w : Flow.Times} {x : Z}
    (a : f =ᶠ[𝓝 w.1] g) (b : f =ᶠ[𝓝 w.2] g) (m : w ∉ closure (aiming g x)) :
    w ∉ closure (aiming f x) := by
  intro y
  apply m
  apply mem_closure_iff_frequently.mpr
  have c := (continuous_fst.tendsto w).eventually a
  have d := (continuous_snd.tendsto w).eventually b
  exact ((mem_closure_iff_frequently.mp y).and_eventually (c.and d)).mono fun u e => by
    obtain ⟨⟨r,p,s⟩,k,t⟩ := e
    exact ⟨r,p,by rwa [← k,← t]⟩

theorem OrdArc.split_moved (h : OrdArc J K p L t R)
    (sp : Graph.SparsePlane J K p) (miss : Level.Missing (StraddleB J K p .plane) L t R)
    (m : PL.Made M)
    (off : ∀ i ∈ Icc L t, (M (Chord.image J K p i)).2 = proj J K p t → i = t)
    (same : ∀ i ∈ Ico L t, ∀ j ∈ Ioc t R, (M (Chord.image J K p j)).1 < (M (Chord.image J K p i)).1 →
      (M (Chord.image J K p i)).2 = (M (Chord.image J K p j)).2 →
      Still (Chord.image J K p) (Icc L R) M i ∧ Still (Chord.image J K p) (Icc L R) M j)
    (order : OrderedAt ((M ∘ Chord.image J K p) '' Icc L t)
      ((M ∘ Chord.image J K p) '' Icc t R) (M (Chord.image J K p t)).2) :
    ∃ N : Strip ≃ₜ Strip, PL.Made N ∧ OpenHalves (N ∘ Chord.image J K p) L t R ∧
      LowerBy (M ∘ Chord.image J K p) (N ∘ Chord.image J K p) (Icc L t) ∧
      LowerBy (M ∘ Chord.image J K p) (N ∘ Chord.image J K p) (Icc t R) := by
  classical
  let k := Chord.image J K p
  let j := (Icc L R).piecewise (M ∘ k) k
  have eq : EqOn j (M ∘ k) (Icc L R) := fun _ m => piecewise_eq_of_mem _ _ _ m
  have st (i) (u : Still k (Icc L R) M i) : j =ᶠ[𝓝 i] k := by
    filter_upwards [eventually_nhdsWithin_iff.mp u] with x a
    by_cases b : x ∈ Icc L R
    · exact (eq b).trans (a b)
    exact piecewise_eq_of_notMem _ _ _ b
  have hi := h.track
  have tr : Flow.Track j L t R :=
    ⟨h.lt,h.tr,(M.continuous.comp_continuousOn hi.cont).congr eq,
      (M.injective.injOn.comp hi.inj (mapsTo_univ _ _)).congr eq.symm⟩
  have wn (x : Flow.Times) (b : x ∈ faults j L t R) :
      x ∈ faults k L t R ∧ proj J K p x.1 ≠ proj J K p t ∧
        j =ᶠ[𝓝 x.1] k ∧ j =ᶠ[𝓝 x.2] k := by
    have a := hi.left (Ico_subset_Icc_self b.1.1)
    have c := hi.right (Ioc_subset_Icc_self b.1.2)
    obtain ⟨f,g,l⟩ := b
    rw [eq a,eq c] at l g
    obtain ⟨z,u⟩ := same _ f.1 _ f.2 l g
    have n := z.at_point a
    have w := u.at_point c
    refine ⟨⟨f,?_⟩,fun e => f.1.2.ne (off _ (Ico_subset_Icc_self f.1)
      ((congrArg Prod.snd n).trans e)),st _ z,st _ u⟩
    simp only [Function.comp_apply,k,n,w] at g l
    exact ⟨g,l⟩
  have q : Misses j L t R := by
    intro S c inc x xs a
    have orig : S ⊆ insert (t,t) (faults k L t R) :=
      fun y m => (inc m).imp_right fun d => (wn _ d).1
    obtain ⟨sub,v,u⟩ := h.misses_away sp miss _ c orig x xs (wn _ a).1 (wn _ a).2.1
    refine ⟨v,?_⟩
    intro y m
    have d := sub m xs
    subst y
    exact reject_aim (wn _ a).2.2.1 (wn _ a).2.2.2 (u m)
  have mt : t ∈ Icc L R := ⟨h.lt.le,h.tr.le⟩
  have good : OrderedAt (j '' Icc L t) (j '' Icc t R) (j t).2 := by
    rw [eq mt,EqOn.image_eq (eq.mono hi.left),EqOn.image_eq (eq.mono hi.right)]
    exact order
  obtain ⟨G,p,g,a,b⟩ := tr.split good q
  have v (i) (mi : i ∈ Icc L R) : G (j i) = (M.trans G) (k i) := congrArg G (eq mi)
  have w {A : Set ℝ} (s : A ⊆ Icc L R) (b : LowerBy j (G ∘ j) A) :
      LowerBy (M ∘ k) (M.trans G ∘ k) A := by
    obtain ⟨r,c,d⟩ := b.of_eq (eq.mono s)
    exact ⟨r,c,fun _ mi => (v _ (s mi)).symm.trans (d _ mi)⟩
  refine ⟨M.trans G,m.trans p,⟨?_,?_,?_⟩,w hi.left a,w hi.right b⟩
  · exact fun i mi => (congrArg Prod.fst (v i (hi.left (Ico_subset_Icc_self mi)))).symm.trans_lt
      (g.below i mi)
  · exact (congrArg Prod.fst (v t mt)).symm.trans g.zero
  exact fun i mi => (g.above i mi).trans_eq (congrArg Prod.fst (v i (hi.right (Ioc_subset_Icc_self mi))))

end
end Tame.Level

end
