module

public import Intrexagon.AwayLimits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {T V S : Set ℝ} {N : Strip ≃ₜ Strip}
variable (q : ShortFrame J K p m L a l t r R)
include q

theorem ShortFrame.left_groups (g : RightPass J K p L l r R V δ M)
    (cl : ordinate J K p l ∈ V) (cr : ordinate J K p r ∈ V)
    (sg : ∀ k ∉ V, Signed m k) (out : t ∉ leftHigh J K p L l r V) :
    groupSigns (M ∘ Chord.image J K p)
      (tests (M ∘ Chord.image J K p) (Ioo l r) (wings L l r R)) (leftHigh J K p L l r V) := by
  apply signs_of_weight
  rintro T sub c ⟨i,mi⟩
  have away (x) (mx : x ∈ T) : ordinate J K p l ≠ ordinate J K p x :=
    fun y => (sub mx).2.1 (y ▸ cl)
  have ext (x) (mx : x ∈ T) : ordinate J K p x ∈ extrema (ordinate J K p) := by
    obtain ⟨b,n,j,mj,u⟩ := sub mx
    exact q.left_extreme b (Ico_subset_Icc_self mj) u (sg _ n) (away _ mx)
      (fun e => out (e.symm ▸ sub mx))
  have on := one_value c (fun _ mx => q.ranks.live _
    (q.ranks.tk.first (sub mx).1)) ext mi
  obtain ⟨s,u⟩ := q.left_choice c (sg _ (sub mi).2.1) (away _ mi)
    (fun _ e => (sub e).1) on (fun a => out (sub a))
  exact ⟨s,fun _ mx => q.safe_left g cr (sub mx).1 (sub mx).2.1 (u _ mx)⟩

theorem ShortFrame.away (cl : ordinate J K p l ∈ V) (cr : ordinate J K p r ∈ V)
    (sg : ∀ k ∉ V, Signed m k) (out : t ∉ leftHigh J K p L l r V)
    (cv : IsClosed V) (pos : 0 < δ) :
    ∃ M, Cleared M (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R)
      Vᶜ (planes V) δ := by
  let f := Chord.image J K p
  have half := half_pos pos
  obtain ⟨M,g⟩ := q.lower_right cr sg cv half
  change RightPass J K p L l r R V (δ/2) M at g
  have free (i) (m : i ∈ leftHigh J K p L l r V) :
      i ∉ closure (wings L l r R) ∧ (M ∘ f) i ∉ planes V := by
    refine ⟨q.ranks.apart _ m.1,?_⟩
    rw [Function.comp_apply,show M (f i) = f i from g.middle m.1]
    exact m.2.1
  obtain ⟨N,w⟩ := (q.ranks.tk.mapped M).submotion (S := leftHigh J K p L l r V) (no_lower _ _) (closed_planes cv) half
    (fun _ h => q.ranks.tk.first h.1) free (q.left_groups g cl cr sg out)
  refine ⟨M.trans N,g.appr.trans w.appr,small_pair g.short w.short,?_,
    fun _ _ mi mj => (w.lock mj).trans (g.lock mi),
    fun i mi => (w.horiz i mi).trans (g.horiz i mi),?_,
    fun L R sub a => w.thin L R sub (g.thin L R sub a)⟩
  · intro x mx
    rw [Homeomorph.trans_apply,show M x = x from g.fixed (.inl mx)]
    exact w.fixed mx
  intro i mi j mj z e
  obtain ⟨u,v,h,b,n⟩ := w.original mi mj z e
  have m := (g.remains _ mi _ mj h b).1
  refine ⟨u.trans (g.middle mi),v.trans m,?_⟩
  intro y
  change ordinate J K p i ∉ V at y
  obtain ⟨x,a⟩ := q.limit_left g cr mi y (subset_closure mj) h b
  have jt : j < l := x.2.lt_of_ne (by
    rintro rfl
    exact y (a.on ▸ cl))
  exact n ⟨mi,y,j,⟨x.1,jt⟩,a⟩

theorem ShortFrame.off_cuts (straight : m = .straight) (pos : 0 < δ) :
    let V : Set ℝ := {0,ordinate J K p l,ordinate J K p r}
    ∃ M, Cleared M (Chord.image J K p) (Icc L R) (Ioo l r) (wings L l r R)
      Vᶜ (planes V) δ := by
  intro V
  refine q.away (by simp [V]) (by simp [V]) (fun _ _ => .inr straight) ?_
    ((finite_singleton _).insert _ |>.insert _ |>.isClosed) pos
  exact fun h => h.2.1 (by simp [V,q.center])

end
end Tame.Level

end
