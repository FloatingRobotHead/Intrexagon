module

public import Intrexagon.RootRun

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def Still (f : ℝ → Strip) (I : Set ℝ) (M : Strip ≃ₜ Strip) (s : ℝ) :=
  ∀ᶠ t in 𝓝[I] s, M (f t) = f t

structure Eject (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop) (F : Set Strip)
    (u : Z) (B : Set ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  fixed : EqOn M id F
  thin : ∀ v, Thin (M ∘ f) I v
  removes : ∀ s ∈ I, (M (f s)).2 = u → s ∉ B ∧ Still f I M s
  keeps : ∀ s ∈ I, ∀ t ∈ I, R s t → (M (f s)).2 = (M (f t)).2 →
    Still f I M s ∧ Still f I M t

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {D O : Set Z}
  {s t δ : ℝ} {u : Z} {x : Strip} {M : Strip ≃ₜ Strip}
variable {A B : Set ℝ} {N : Strip ≃ₜ Strip}

theorem Still.at_point (h : Still f I M s) (m : s ∈ I) : M (f s) = f s :=
  h.self_of_nhdsWithin m

theorem Still.trans (h : Still f I M s) (g : Still (M ∘ f) I N s) :
    Still f I (M.trans N) s := by
  filter_upwards [h,g] with t a b using b.trans a

theorem Eject.refl (q : ∀ v, Thin f I v) (R : ℝ → ℝ → Prop) (F : Set Strip) (u : Z)
    (z : ∀ s ∈ visits f I u, s ∉ B) :
    Eject f I R F u B (Homeomorph.refl Strip) := by
  have e (s) : Still f I (Homeomorph.refl Strip) s := Eventually.of_forall fun _ => rfl
  exact ⟨(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,fun _ => rfl,fun _ _ => rfl,
    q,fun s h y => ⟨z s ⟨h,y⟩,e _⟩,fun _ _ _ _ _ _ => ⟨e _,e _⟩⟩

theorem Eject.trans (m : Eject f I R F u B M) (n : Eject (M ∘ f) I R F u A N) :
    Eject f I R F u (B ∪ A) (M.trans N) := by
  refine ⟨m.approx.trans n.approx,fun x => (n.height _).trans (m.height x),
    Level.fixed_trans m.fixed n.fixed,n.thin,?_,?_⟩
  · intro s a e
    obtain ⟨v,y⟩ := n.removes s a e
    have eq : (M (f s)).2 = u := (congrArg Prod.snd (y.at_point a)).symm.trans e
    obtain ⟨w,z⟩ := m.removes s a eq
    exact ⟨not_or.mpr ⟨w,v⟩,z.trans y⟩
  intro s a t b r e
  obtain ⟨v,w⟩ := n.keeps s a t b r e
  have eq : (M (f s)).2 = (M (f t)).2 :=
    (congrArg Prod.snd (v.at_point a)).symm.trans (e.trans (congrArg Prod.snd (w.at_point b)))
  obtain ⟨x,y⟩ := m.keeps s a t b r eq
  exact ⟨x.trans v,y.trans w⟩

theorem Eject.visits (m : Eject f I R F u B M) :
    visits (M ∘ f) I u ⊆ visits f I u := by
  rintro s ⟨a,y⟩
  exact ⟨a,(congrArg Prod.snd ((m.removes _ a y).2.at_point a)).symm.trans y⟩

variable {ι : Type*} {h : Profile ι} {G : ι → Z ≃ₜ Z} {i : ι}

theorem Placed.still (p : Placed D h G M) (c : ContinuousOn f I)
    (m : s ∈ I) (l : ∀ᶠ v in 𝓝[I] s, h.gate i (f v).1 = 1)
    (e : Engulf.Germ (G i) (f s).2) : Still f I M s := by
  filter_upwards [l,(c.snd s m).eventually e] with t w k
  exact Prod.ext (p.height _) ((p.plateau _ _ w).trans k)

theorem Placed.still_out (p : Placed D h G M) (c : ContinuousOn f I)
    (m : s ∈ I) (n : (f s).2 ∉ closure D) : Still f I M s := by
  filter_upwards [(c.snd s m).preimage_mem_nhdsWithin
    (isClosed_closure.isOpen_compl.mem_nhds n)] with v w
  exact p.outside _ (fun q => w (subset_closure q))

end
end Tame.Clear

end
