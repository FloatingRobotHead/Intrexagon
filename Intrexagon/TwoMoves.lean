module

public import Intrexagon.LowerMotion
public import Intrexagon.OpenSign
public import Intrexagon.PartialOrderMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

structure Cleared (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q V : Set ℝ)
    (F : Set Strip) (δ : ℝ) : Prop where
  appr : Made M
  short : Small M δ
  fixed : EqOn M id F
  lock : V ⊆ {0} → ∀ i ∈ closure P, i ∈ closure Q → M (f i) = f i
  horiz : ∀ i ∈ I, (M (f i)).2.1 = (f i).2.1
  remains : ∀ i ∈ P, ∀ j ∈ Q, (M (f j)).1 < (M (f i)).1 →
    (M (f i)).2 = (M (f j)).2 → M (f i) = f i ∧ M (f j) = f j ∧ (f i).2.2 ∉ V
  thin : ∀ L R, Icc L R ⊆ I → (∀ u, Thin f (Icc L R) u) →
    ∀ u, Thin (M ∘ f) (Icc L R) u

variable {f k : ℝ → Strip} {I P Q S T V : Set ℝ} {F G : Set Strip} {δ i j : ℝ}
  {M N : Strip ≃ₜ Strip}

theorem Cleared.order (h : Cleared M f I P Q V F δ) (all : ∀ i ∈ P, (f i).2.2 ∈ V) :
    WholeBefore (M ∘ f) P Q :=
  fun i mi j mj same => le_of_not_gt fun g => (h.remains _ mi _ mj g same).2.2 (all _ mi)

theorem Partial.original (h : Partial M f I P Q S F δ) (mi : i ∈ P) (mj : j ∈ Q)
    (lo : (M (f j)).1 < (M (f i)).1) (e : (M (f i)).2 = (M (f j)).2) :
    M (f i) = f i ∧ M (f j) = f j ∧
      (f j).1 < (f i).1 ∧ (f i).2 = (f j).2 ∧ i ∉ S := by
  obtain ⟨a,b⟩ := h.remains _ mi _ mj lo e
  have q : M (f j) = f j := h.lock (subset_closure mj)
  rw [a,q] at lo e
  exact ⟨a,q,lo,e,b⟩

theorem Partial.finish (h : Partial M f I P Q S F δ)
    (cover : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
      (f i).2.2 ∈ V → i ∈ S) : Cleared M f I P Q V F δ := by
  refine ⟨h.appr,h.short,h.fixed,fun _ _ _ m => h.lock m,h.horiz,?_,h.thin⟩
  intro i mi j mj lo e
  obtain ⟨a,b,z,u,n⟩ := h.original mi mj lo e
  exact ⟨a,b,fun v => n (cover _ mi _ mj z u v)⟩

theorem small_pair (a : Small M (δ/2)) (b : Small N (δ/2)) : Small (M.trans N) δ :=
  fun x => (dist_triangle (N (M x)) (M x) x).trans_lt
    ((add_lt_add (b _) (a _)).trans_eq (add_halves δ))

theorem Partial.then_low (h : Partial M f I P Q S G (δ/2)) (fg : F ⊆ G)
    (w : LowPartial N (M ∘ f) I P Q T F (δ/2))
    (cover : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
      (f i).2.2 ∈ V → i ∈ S ∨ j ∈ T) : Cleared (M.trans N) f I P Q V F δ := by
  refine ⟨h.appr.trans w.appr,small_pair h.short w.short,?_,
    fun _ _ mi mj => (w.lock mi).trans (h.lock mj),?_,?_,?_⟩
  · intro x m
    have z : M x = x := h.fixed (fg m)
    rw [Homeomorph.trans_apply,z]
    exact w.fixed m
  · intro i mi
    exact (w.horiz i mi).trans (h.horiz i mi)
  · intro i mi j mj lo e
    obtain ⟨b,r⟩ := w.remains _ mi _ mj lo e
    have a : N ((M ∘ f) i) = (M ∘ f) i := w.lock (subset_closure mi)
    change (N ((M ∘ f) j)).1 < (N ((M ∘ f) i)).1 at lo
    change (N ((M ∘ f) i)).2 = (N ((M ∘ f) j)).2 at e
    rw [a,b] at lo e
    obtain ⟨u,v,z,y,n⟩ := h.original mi mj lo e
    exact ⟨a.trans u,b.trans v,fun t => (cover i mi j mj z y t).elim n r⟩
  exact fun L R inc tf => w.thin L R inc (h.thin L R inc tf)

def frozenPrefix (k : ℝ → Strip) (I : Set ℝ) (w y : ℝ) :=
  {i ∈ I | i ≤ w ∧ (k i).2.2 = y}

theorem Pieces.frozen {w y : ℝ} (h : Pieces k I P Q) (s : LowerBy k f I) :
    IsClosed (f '' frozenPrefix k I w y) := by
  have e : f '' frozenPrefix k I w y =
      (f '' (I ∩ Iic w)) ∩ {z : Strip | z.2.2 = y} := by
    ext x
    constructor
    · rintro ⟨i,⟨mi,iw,eq⟩,rfl⟩
      exact ⟨⟨i,⟨mi,iw⟩,rfl⟩,(congrArg Prod.snd (s.fixed mi)).trans eq⟩
    rintro ⟨⟨i,⟨mi,iw⟩,rfl⟩,eq⟩
    exact ⟨i,⟨mi,iw,(congrArg Prod.snd (s.fixed mi)).symm.trans eq⟩,rfl⟩
  rw [e]
  exact ((h.comp.inter_right isClosed_Iic).image_of_continuousOn
    ((h.lower s).cont.mono inter_subset_left)).isClosed.inter
    (isClosed_eq continuous_snd.snd continuous_const)

theorem weight_order {x y u v r : ℝ} (p : r ≠ 0)
    (lt : x < y → u < v) (gt : y < x → v < u)
    (le : r * (y-x) ≤ 0) (eq : x = y → u = v) : r * (v-u) ≤ 0 := by
  rcases lt_or_gt_of_ne p with n|n
  · have a : x ≤ y := sub_nonneg.mp (nonneg_of_mul_nonpos_right le n)
    have b : u ≤ v := a.lt_or_eq.elim (fun e => (lt e).le) (fun e => (eq e).le)
    exact mul_nonpos_of_nonpos_of_nonneg n.le (sub_nonneg.mpr b)
  have a : y ≤ x := sub_nonpos.mp (nonpos_of_mul_nonpos_right le n)
  have b : v ≤ u := a.lt_or_eq.elim (fun e => (gt e).le) (fun e => (eq e.symm).ge)
  exact mul_nonpos_of_nonneg_of_nonpos n.le (sub_nonpos.mpr b)

end
end Tame.Flow

end
