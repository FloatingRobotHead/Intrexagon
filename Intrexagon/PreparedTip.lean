module

public import Intrexagon.HighErrors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

def Tracks (g : ℝ → Strip) (b : ℝ) (P : Set ℝ) (y : ℝ → Z) :=
  ∀ V ∈ 𝓝[insert b P] b, ∀ᶠ s in 𝓝[insert b P] b, (g s).2 ∈ convexHull ℝ (y '' V)

structure PreparedTip (J : Camera) (K : Knot) (p L t R A b C : ℝ)
    (f g : ℝ → Strip) (P Q Y : Set ℝ) (F : Set Strip) : Prop where
  base : OrdinaryData J K p L t R A b C f P Q F
  guard : GuardAt J K p A b C P Q Y
  nz : ordinate J K p b ≠ 0
  frame : HalfFrame g A b C t P Q F
  center : g t ∈ F → (g t).2 ∉ ErrorFootprint g P Q
  apart : (g t).2 ≠ (g b).2
  traces : Traced J K p g (Icc A C) P Q
  weak : WeakErrors g (Icc A C) P Q
  equal : EqOn g f (insert b Q)
  buffer : ∃ z < (g b).1, ∀ s ∈ P, (g s).2 = (g b).2 → (g s).1 < z
  tracks : Tracks g b P (proj J K p)

def PreparedMoves : Prop :=
  ∀ {J K p L t R A b C f g P Q Y F}, PreparedTip J K p L t R A b C f g P Q Y F →
    OpenMotion g A C P Q F

variable {A b C e p L t R ε δ i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Camera} {K : Knot} {M : Strip ≃ₜ Strip}
variable {Y : Set ℝ} {x y z a d l r : ℝ}

theorem HighPush.tracks (w : HighPush f A b C P Q z F (nearbyHull (proj J K p) P b) M)
    (h : MarkedRanks f A b C P Q) (view : SameView J K p f (Icc A C) b) :
    Tracks (M ∘ f) b P (proj J K p) := by
  intro V v
  have sub : insert b P ⊆ Icc A C := insert_subset h.mb h.tk.first
  obtain ⟨ρ,q,j⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr v))
  filter_upwards [self_mem_nhdsWithin,v,view.filter_mono (nhdsWithin_mono _ sub),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b (half_pos q))] with s m n y d
  by_cases e : M (f s) = f s
  · exact subset_convexHull ℝ _ ⟨s,n,(congrArg Prod.snd e).trans y |>.symm⟩
  have l : 2 * dist s b < ρ := by linarith [mem_ball.mp d]
  have t : P ∩ ball b (2 * dist s b) ⊆ V :=
    fun _ h => j (ball_subset_ball l.le h.2) (mem_insert_of_mem _ h.1)
  exact convexHull_mono (image_mono t) (w.change _ (sub m) e).inside

theorem PreparedMoves.capped (w : PreparedMoves) (h : OrdinaryData J K p L t R A b C f P Q F)
    (nz : ordinate J K p b ≠ 0) (r : GuardAt J K p A b C P Q Y) (cap : Capped f b Y) :
    OpenMotion f A C P Q F := by
  intro δ pos
  obtain ⟨ε,e,stable⟩ := h.frame.stable
  have q := half_pos pos
  obtain ⟨z,M,m,a⟩ := r.push_high h nz cap (lt_min e q)
  have fr := stable M (fun x => (m x).trans_le (min_le_left _ _)) a.fixed
    (a.thin ordConnected_Icc h.frame.thin)
  have n := (a.traced h.frame.ranked h.traces).errors fr.tk h.dust.sparse
  have pt : M (f t) = f t := h.pin.elim (fun u => a.fixed u)
    (fun u => a.other h.frame.ranked (mem_insert_of_mem _ u))
  have y : (M ∘ f) t ∈ F → ((M ∘ f) t).2 ∉ ErrorFootprint (M ∘ f) P Q := by
    rintro pin ⟨i,⟨mi,j,mj,lt,eq⟩,hit⟩
    obtain ⟨z,v,e,_⟩ := a.low h.frame.ranked mi mj lt eq
    simp only [Function.comp_apply,z,pt] at hit pin
    exact h.center pin ⟨i,⟨mi,j,mj,v,e⟩,hit⟩
  have l := a.other h.frame.ranked
  have b0 : (M ∘ f) b = f b := l (mem_insert _ _)
  have motion : OpenMotion (M ∘ f) A C P Q F := by
    by_cases hit : (f b).2 ∈ ErrorFootprint (M ∘ f) P Q
    · have mb := Ioo_subset_Icc_self h.frame.cut
      have same := (h.fiber.2 nz b mb rfl).1
      have tr := a.tracks h.frame.ranked same
      refine w (f := f) (Y := Y) ⟨h,r,nz,fr,y,?_,a.traced h.frame.ranked h.traces,n,l,?_,tr⟩
      · rw [b0]
        simp only [Function.comp_apply,pt]
        exact h.apart ((congrArg Prod.snd (same.here mb)).trans_ne nz)
      rw [b0]
      exact ⟨z,a.cut,a.low_band h.frame.ranked hit⟩
    exact open_of_clear_cut fr n y (by rwa [b0])
  obtain ⟨N,d,s,k,o,x⟩ := motion _ q
  exact ⟨_,a.approx.trans d,small_pair (fun u => (m u).trans_le (min_le_right _ _)) s,
    fixed_trans a.fixed k,o,x⟩

theorem PreparedMoves.clear (w : PreparedMoves) (h : OrdinaryData J K p L t R A b C f P Q F) :
    OpenMotion f A C P Q F := by
  by_cases hit : (f b).2 ∈ ErrorFootprint f P Q
  · obtain ⟨nz,guard⟩ := h.guided hit
    obtain ⟨Y,r⟩ := guard.has_outer
    intro δ pos
    obtain ⟨M,ap,m,fix,g,c⟩ := h.cap nz r (half_pos pos)
    obtain ⟨N,a,n,v,y,q⟩ := w.capped g nz r c _ (half_pos pos)
    exact ⟨_,ap.trans a,small_pair m n,fixed_trans fix v,y,q⟩
  exact open_of_clear_cut h.frame h.weak h.center hit

end
end Tame.Level

end
