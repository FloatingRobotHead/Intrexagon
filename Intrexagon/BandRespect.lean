module

public import Intrexagon.BandSystem
public import Intrexagon.Liftable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

structure Move (D A B X : Set Z) (G : Z ≃ₜ Z) : Prop where
  approx : PL.Made G
  lift : Liftable D G
  off : ∀ x ∉ D, Engulf.Germ G x
  image : G '' A = B
  fix : ∀ x ∈ A, G x ∈ X → Engulf.Germ G x

def Respects {ι : Type*} (D : Set Z) (W : ι → Set (Set Z)) (E F : ι → Set Z) :=
  ∀ i, ∃ G, Move D (E i) (F i) (closure (⋃₀ W i)) G

variable {ι : Type*} {R : ι → ι → Prop} {D T V B : Set Z} {u : Z} {E F H : ι → Set Z}
  {W : ι → Set (Set Z)} {i j : ι} {G M : Z ≃ₜ Z}
variable {A C X Y : Set Z}

theorem Move.refl (D A X : Set Z) : Move D A A X (Homeomorph.refl Z) :=
  ⟨(PL.linear (ContinuousLinearEquiv.refl ℝ Z)).made,Liftable.refl _,
    fun _ _ => Eventually.of_forall fun _ => rfl,Set.image_id _,
    fun _ _ _ => Eventually.of_forall fun _ => rfl⟩

theorem Move.trans (g : Move D A B X G) (h : Move D B C X M) :
    Move D A C X (G.trans M) := by
  refine ⟨g.approx.trans h.approx,g.lift.trans h.lift,fun x n => (g.off x n).join (h.off x n),?_,?_⟩
  · rw [← h.image,← g.image,image_image]
    rfl
  intro x z v
  have l : G x ∈ B := g.image ▸ mem_image_of_mem G z
  have q := h.fix _ l v
  have r := g.fix _ z (by rw [← q.here]; exact v)
  rw [r.here] at q
  exact r.join q

theorem Move.protect (g : Move D A B X G) (x : Z) (m : x ∈ B) (v : x ∈ X) :
    x ∈ A ∧ Engulf.Germ G x := by
  rw [← g.image] at m
  obtain ⟨y,h,rfl⟩ := m
  have t := g.fix _ h v
  rw [t.here]
  exact ⟨h,t⟩

theorem Move.restrict (g : Move D A B X G) (h : Y ⊆ X) : Move D A B Y G :=
  ⟨g.approx,g.lift,g.off,g.image,fun _ z m => g.fix _ z (h m)⟩

theorem Move.attached (g : Move D A B X G) (c : IsConnected (A ∪ Dᶜ)) :
    IsConnected (B ∪ Dᶜ) := by
  have eq : G '' Dᶜ = Dᶜ := by
    have e (x) (h : x ∈ Dᶜ) : G x = x := (g.off x h).here
    exact Subset.antisymm (by rintro _ ⟨x,h,rfl⟩; rwa [e _ h])
      (fun x h => ⟨x,h,e _ h⟩)
  have q := c.image G G.continuous.continuousOn
  rwa [image_union,eq,g.image] at q

theorem Respects.refl (D : Set Z) (W : ι → Set (Set Z)) (E : ι → Set Z) : Respects D W E E :=
  fun _ => ⟨_,Move.refl _ _ _⟩

theorem Respects.trans (f : Respects D W E F) (h : Respects D W F H) : Respects D W E H := by
  intro i
  obtain ⟨G,g⟩ := f i
  obtain ⟨M,m⟩ := h i
  exact ⟨_,g.trans m⟩

theorem Respects.field (f : Respects D W E F) (a : Field D E) : Field D F := by
  obtain ⟨L,h,b,x⟩ := a.attached
  refine ⟨a.op,?_,L,h,b,?_⟩
  · intro i
    obtain ⟨G,g⟩ := f i
    rw [← g.image]
    exact (a.comp i).image G.continuous
  intro i
  obtain ⟨G,g⟩ := f i
  have v : Move L (E i) (F i) (closure (⋃₀ W i)) G :=
    ⟨g.approx,g.lift.mono h,fun y n => g.off y (fun u => n (h u)),g.image,g.fix⟩
  exact v.attached (x i)

def Apart {ι : Type*} (W : ι → Set (Set Z)) (E : ι → Set Z) :=
  ∀ i, ∀ V ∈ W i, Disjoint (E i) V

theorem Respects.apart (f : Respects D W E F) (a : Apart W E) : Apart W F := by
  intro i V v
  obtain ⟨G,g⟩ := f i
  apply disjoint_left.mpr
  intro x h s
  exact disjoint_left.mp (a i _ v)
    (g.protect _ h (subset_closure (subset_sUnion_of_mem v s))).1 s

theorem common_side (a : Layout D R E W) (k : Apart W F)
    (x : u ∈ F i) (r : R i j) (y : u ∈ F j) :
    u ∈ closure (⋃₀ W i) ∧ u ∈ closure (⋃₀ W j) := by
  obtain ⟨V,v,w,l⟩ := a.facing i j r
  have p : u ∈ closure V := not_not.mp (disjoint_left.mp (k _ _ w) y)
  have q : u ∈ closure (opposite V) := by rw [l]; exact disjoint_left.mp (k _ _ v) x
  exact ⟨closure_mono (subset_sUnion_of_mem v) p,closure_mono (subset_sUnion_of_mem w) q⟩

theorem Respects.fewer (f : Respects D W F H) (a : Layout D R E W) (k : Apart W F) (u : Z) :
    active R H u ⊆ active R F u := by
  rintro i ⟨x,j,r,y⟩
  obtain ⟨p,q⟩ := common_side a (f.apart k) x r y
  obtain ⟨_,b⟩ := f i
  obtain ⟨_,c⟩ := f j
  exact ⟨(b.protect _ x p).1,j,r,(c.protect _ y q).1⟩

theorem Respects.cover (f : Respects D W E F) (a : Layout D R E W)
    (t : sparse D T R E) (i : ι) : (F i ∩ closure (⋃₀ W i)) ∩ D ⊆ T := by
  obtain ⟨G,g⟩ := f i
  rintro x ⟨⟨h,k⟩,m⟩
  exact a.cover t i ⟨⟨(g.protect _ h k).1,k⟩,m⟩

end
end Tame.Clear

end
