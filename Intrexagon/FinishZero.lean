module

public import Intrexagon.ZeroRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j b L R δ : ℝ} {J : Camera} {K : Knot} {m : Mode} {I P Q : Set ℝ} {s : Bool}
  {f g : ℝ → Strip} {M N : Strip ≃ₜ Strip} {F : Set Strip}

theorem OffStage.zero_motion (h : OffStage J K p m s M f I P Q F (δ/2))
    (a : Aligned J K p s I f) (tk : Pieces f I P Q)
    (flat : FlatErrors J K p P Q) (sep : ∀ j ∈ Q, j ∉ closure P)
    (cf : IsClosed F) (pos : 0 < δ)
    (out : ∀ j ∈ zeroLows J K p P Q, f j ∉ F) :
    ∃ N, LowPartial N (M ∘ f) I P Q (zeroLows J K p P Q)
      (F ∪ zeroShield J K p s I f) (δ/2) := by
  have q := tk.mapped M
  apply q.low_motion (S := zeroLows J K p P Q) (cf.union shield_closed) (half_pos pos) (fun _ e => tk.last e.1)
  · intro j mj
    refine ⟨sep _ mj.1,?_⟩
    obtain ⟨i,mi,b,y⟩ := mj.2
    rw [h.still a (tk.last mj.1) (b.on.trans y)]
    exact not_or.mpr ⟨out _ mj,a.shield_away tk flat mj⟩
  intro T sub _
  have ok (i) (mi : i ∈ T) :=
    q.below (sep _ (sub mi).1) (h.safe_zero a tk flat (sub mi))
  cases s with
  | true => exact Or.inr ok
  | false => exact Or.inl (by simpa [weight] using ok)

theorem OffStage.combine (h : OffStage J K p m s M f I P Q F (δ/2))
    (a : Aligned J K p s I f) (tk : Pieces f I P Q)
    (v : LowPartial N (M ∘ f) I P Q (zeroLows J K p P Q)
      (F ∪ zeroShield J K p s I f) (δ/2)) :
    Cleared (M.trans N) f I P Q {y | Signed m y} F δ ∧
      Protects J K p m P Q (M.trans N) f := by
  refine ⟨⟨h.appr.trans v.appr,small_pair h.short v.short,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x mx
    have e : M x = x := h.fixed mx
    rw [Homeomorph.trans_apply,e]
    exact v.fixed (Or.inl mx)
  · intro sub i mi _
    have e : m = .plane := by
      cases m with
      | plane => rfl
      | straight => exact (one_ne_zero (sub (show (1:ℝ) ∈ {y | Signed .straight y} from Or.inr rfl))).elim
    exact (v.lock mi).trans (congrFun (h.plane e) (f i))
  · exact fun i mi => (v.horiz i mi).trans (h.horiz i mi)
  · intro i mi j mj lt e
    obtain ⟨gj,n⟩ := v.remains _ mi _ mj lt e
    have gi : N ((M ∘ f) i) = (M ∘ f) i := v.lock (subset_closure mi)
    change (N ((M ∘ f) j)).1 < (N ((M ∘ f) i)).1 at lt
    change (N ((M ∘ f) i)).2 = (N ((M ∘ f) j)).2 at e
    rw [gj,gi] at lt e
    have ii := tk.first mi
    have jj := tk.last mj
    have mat := a.match_zero h.stop ii jj e
    have yi : ordinate J K p i ≠ 0 := fun y =>
      n ⟨mj,i,mi,h.zero_bond a ii jj (mat.mp y) lt e,y⟩
    have yj := mt mat.mpr yi
    cases m with
    | straight => exact (lt.not_ge (h.line rfl i ⟨mi,yi⟩ j ⟨mj,yj⟩ e)).elim
    | plane =>
      have stop (z : Strip) : M z = z := congrFun (h.plane rfl) z
      have nz : (f i).2.2 ≠ 0 := fun y => yi ((a.side _ ii).mp (by simp [otherSide,y]))
      exact ⟨gi.trans (stop _),gj.trans (stop _),fun y => nz (signed_plane y)⟩
  · exact fun l r inc t0 => v.thin l r inc (h.thin l r inc t0)
  intro i mi j mj b ns
  have plane : m = .plane := by cases m <;> first | rfl | exact (ns (Or.inr rfl)).elim
  have fix (x) (m0 : x ∈ I) (nz : ordinate J K p x ≠ 0) :
      ((M.trans N) : Strip → Strip) =ᶠ[𝓝 (f x)] id := by
    filter_upwards [a.shield_mem m0 nz] with y hy
    have e : M y = y := congrFun (h.plane plane) _
    rw [Homeomorph.trans_apply,e]
    exact v.fixed (Or.inr hy)
  have yi : ordinate J K p i ≠ 0 := fun z => ns (Or.inl z)
  exact ⟨fix i (tk.first mi) yi,fix j (tk.last mj) (b.on.trans_ne yi)⟩

theorem Aligned.clear (a : Aligned J K p s I f) (tk : Pieces f I P Q)
    (pre : ∀ L R, Icc L R ⊆ I → ∀ z, Thin (Chord.image J K p) (Icc L R) z)
    (off : OffOrders J K p m I P Q)
    (flat : FlatErrors J K p P Q) (sep : ∀ j ∈ Q, j ∉ closure P)
    (cf : IsClosed F) (out : LowRoom J K p f P Q F) :
    ClearsSigned J K p m f I P Q F := by
  intro δ pos
  obtain ⟨M,h⟩ := a.preliminary tk.first tk.last pre off cf (half_pos pos) out
  have low (j) (mj : j ∈ zeroLows J K p P Q) : f j ∉ F := by
    obtain ⟨m,i,mi,b,_⟩ := mj
    exact (out i mi j m b).1
  obtain ⟨N,v⟩ := h.zero_motion a tk flat sep cf pos low
  obtain ⟨g,z⟩ := h.combine a tk v
  refine ⟨M.trans N,g,z,?_⟩
  intro e i mi y
  have nz := abs_pos.mp (pos.trans y)
  filter_upwards [a.shield_mem mi nz] with x mx
  have ex : M x = x := congrFun (h.plane e) x
  rw [Homeomorph.trans_apply,ex]
  exact v.fixed (Or.inr mx)

end
end Tame.Level

end
