module

public import Intrexagon.Sweep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def Missing (f : ℝ → Strip) (J : Z ≃ₜ Z) (m s t : ℝ) :=
  (J (f s).2).2 - (J (f t).2).2 ≤ m * |(J (f s).2).1 - (J (f t).2).1|

def Regime (f : ℝ → Strip) (R : ℝ → ℝ → Prop) (A B : Set ℝ) :=
  (∀ s ∈ A, ∀ t ∈ B, ¬ R s t) ∨
    ∃ J m, 0 ≤ m ∧ ∀ s ∈ A, ∀ t ∈ B, R s t ∧ Missing f J m s t

def Needed {ι : Type*} (R : ℝ → ℝ → Prop) (A : ι → Set ℝ) (i j : ι) :=
  ∃ s ∈ A i, ∃ t ∈ A j, R s t

structure Stage {ι : Type*} (f : ℝ → Strip) (I : Set ℝ) (R : ℝ → ℝ → Prop)
    (F : Set Strip) (O : Set Z) (A : ι → Set ℝ) (h : Profile ι) : Prop where
  spatial : Field O (fun i => Tip.shadow f (A i))
  comparisons : ∀ i j, Regime f R (A i) (A j)
  sub : ∀ i, A i ⊆ I
  locate : ∀ s ∈ I, (f s).2 ∈ O → ∃ i, s ∈ A i ∧ ∀ᶠ t in 𝓝[I] s, h.gate i (f t).1 = 1
  safe : ∀ x ∈ F, x.2 ∈ O → ∀ i, h.gate i x.1 = 0

variable {f : ℝ → Strip} {I : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {D K O T : Set Z}
  {s t : ℝ} {u : Z} {x : Strip} {M : Strip ≃ₜ Strip}
variable {ι : Type*} {A : ι → Set ℝ} {h : Profile ι}
  {G : ι → Z ≃ₜ Z} {E : ι → Set Z} {i j : ι}

theorem Stage.valid (a : Stage f I R F O A h) :
    valid (Needed R A) (fun i => Tip.shadow f (A i)) := by
  rintro i j ⟨s,h,t,k,r⟩
  rcases a.comparisons i j with n|⟨J,m,p,b⟩
  · exact (n _ h _ k r).elim
  refine ⟨⟨(f s).2,s,h,rfl⟩,⟨(f t).2,t,k,rfl⟩,J,m,p,?_⟩
  rintro _ ⟨_,⟨x,mx,rfl⟩,rfl⟩ _ ⟨_,⟨y,my,rfl⟩,rfl⟩
  exact (b x mx y my).2

theorem Stage.necessary (a : Stage f I R F O A h)
    (i j) (r : links (Needed R A) i j) (s) (ms : s ∈ A i) (t) (mt : t ∈ A j) :
    R s t ∨ R t s := by
  have all {i j s t} (r : Needed R A i j) (hs : s ∈ A i) (ht : t ∈ A j) : R s t := by
    rcases a.comparisons i j with n|⟨_,_,_,b⟩
    · obtain ⟨_,x,_,y,z⟩ := r
      exact (n _ x _ y z).elim
    exact (b s hs t ht).1
  exact r.imp (fun w => all w ms mt) (fun w => all w mt ms)

theorem Stage.sparse (a : Stage f I R F O A h)
    (t : ∀ i j, ∀ s ∈ A i, ∀ v ∈ A j, R s v → ∀ x, (f s).2 = x → (f v).2 = x → x ∈ T) :
    sparse D T (links (Needed R A)) (fun i => Tip.shadow f (A i)) := by
  rintro x _ ⟨i,⟨s,ms,e⟩,j,r,y,mj,b⟩
  rcases a.necessary i j r _ ms _ mj with w|w
  · exact t i j s ms y mj w x e b
  exact t j i y mj s ms w x b e

theorem Stage.chart (a : Stage f I R F O A h) (d : D ⊆ O) (p : Placed D h G M)
    (m : s ∈ I) (z : (f s).2 ∈ D) : localChart f I M s := by
  obtain ⟨i,_,y⟩ := a.locate s m (d z)
  exact ⟨G i,y.mono fun _ w => p.plateau _ _ w⟩

theorem Stage.result (a : Stage f I R F O A h) (d : D ⊆ O) (k : K ⊆ D)
    (g : ∀ i, Move D (Tip.shadow f (A i)) (E i) {x | i ∈ active (links (Needed R A)) E x} (G i))
    (off : ∀ i j, links (Needed R A) i j → Disjoint (E i ∩ E j) K) (p : Placed D h G M) :
    Sweep f I R F D K M := by
  refine ⟨p.approx,p.height,p.safe (fun x m y => a.safe _ m (d y)),p.outside,fun _ => a.chart d p,?_⟩
  intro s ms t mt r e
  have eq : (f s).2 ∈ D ↔ (f t).2 ∈ D := by rw [← stays_in_patch p.outside,e,stays_in_patch p.outside]
  by_cases z : (f s).2 ∈ D
  · obtain ⟨i,l,u⟩ := a.locate s ms (d z)
    obtain ⟨j,y,w⟩ := a.locate t mt (d (eq.mp z))
    have ij : links (Needed R A) i j := Or.inl ⟨s,l,t,y,r⟩
    have si := p.plateau i (f s) (u.self_of_nhdsWithin ms)
    have tj := p.plateau j (f t) (w.self_of_nhdsWithin mt)
    have vi : (f s).2 ∈ Tip.shadow f (A i) := ⟨s,l,rfl⟩
    have vj : (f t).2 ∈ Tip.shadow f (A j) := ⟨t,y,rfl⟩
    have mi : G i (f s).2 ∈ E i := (g i).image ▸ mem_image_of_mem _ vi
    have mj : G j (f t).2 ∈ E j := (g j).image ▸ mem_image_of_mem _ vj
    have b := si.symm.trans (e.trans tj)
    have mj' : G i (f s).2 ∈ E j := by rwa [b]
    have mi' : G j (f t).2 ∈ E i := by rwa [← b]
    have x := ((g i).fix _ vi ⟨mi,j,ij,mj'⟩).here
    have z' := ((g j).fix _ vj ⟨mj,i,Or.symm ij,mi'⟩).here
    exact ⟨Prod.ext (p.height _) (si.trans x),Prod.ext (p.height _) (tj.trans z'),
      fun o => disjoint_left.mp (off _ _ ij) ⟨mi,mj'⟩ (by rwa [x])⟩
  exact ⟨p.outside _ z,p.outside _ (fun h => z (eq.mpr h)),fun v => z (k v)⟩

theorem Stage.sweep [Finite ι] (a : Stage f I R F O A h)
    (q : Graph.Thin (bad f I R))
    (k : IsCompact K) (s : K ⊆ D) (o : IsOpen D) (d : D ⊆ O) :
    ∃ M, Sweep f I R F D K M := by
  obtain ⟨E,v,_,n⟩ := (renew D (Needed R A)).clear q k s (a.spatial.restrict d o)
    (a.sparse fun i j s m t n r _ e w => ⟨s,a.sub i m,t,a.sub j n,r,e,w⟩) a.valid
  choose G g using v.move
  obtain ⟨M,p⟩ := h.place (fun i => (g i).lift)
  exact ⟨M,a.result d s g n p⟩

end
end Tame.Clear

end
