module

public import Intrexagon.LevelEnds
public import Intrexagon.OnLevel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

def NoTies (J : Camera) (K : Knot) (p t : ℝ) :=
  Clean (J.X ∘ K.curve) (J.L ∘ K.curve) (catalog (signal J K p) t) p

variable {J : Camera} {K : Knot} {i j p t x z y s : ℝ} {S : Set ℝ}

theorem pins_neg (g : ℝ → ℝ) (t : ℝ) : pins (-g) t = pins g t := by
  have e : bothSet (-g) = bothSet g := by
    ext i
    simp [bothSet,and_comm]
  have h : listed (-g) = listed g := by ext i; simp [listed]
  simp [pins,e,h]

theorem catalog_neg (g : ℝ → ℝ) (t : ℝ) : catalog (-g) t = catalog g t := by
  have eq : keep (-g) = keep g := by
    funext u
    ext i
    simp [keep,and_comm]
  simp [catalog,family,eq,pins_neg]

theorem flip_mark (m : AtPlane J K p i x z) : AtPlane (opposite J) K p i x z :=
  ⟨m.height,m.denom,m.horiz,by rw [opposite_signal,Pi.neg_apply,m.level,neg_zero]⟩

theorem NoTies.flip (h : NoTies J K p t) : NoTies (opposite J) K p t := by
  unfold NoTies
  rw [opposite_signal,catalog_neg]
  exact h

theorem pinpoint (m : AtPlane J K p i x z) (h : i ∈ pins (signal J K p) t) :
    Mark J K p (catalog (signal J K p) t) {i} i x z := by
  refine ⟨m,mem_singleton _,?_,{i},Or.inr ⟨i,h,rfl⟩,Eventually.of_forall fun _ => Iff.rfl⟩
  rintro u (rfl : u = i)
  exact m.level

theorem near_mark (m : AtPlane J K p i x z) (h : S ∈ 𝓝 i) :
    Mark J K p (catalog (signal J K p) t) (keep (signal J K p) i ∩ S) i x z := by
  obtain ⟨o,v,f,R,u,e⟩ := mark_near m h
  exact ⟨o,v,f,R,Or.inl u,e⟩

theorem NoTies.distinct (h : NoTies J K p t) (m : AtPlane J K p i x z)
    (n : AtPlane J K p j x y) (ne : z ≠ y)
    (pin : i ∈ pins (signal J K p) t) : j ∉ pins (signal J K p) t := by
  intro same
  exact pinned_fixed n 1 x ((Clean.movable h (pinpoint m pin) (pinpoint n same) ne one_ne_zero x).resolve_left
    (pinned_fixed m _ _))

private theorem larger {W : Set ℝ} (sub : W ⊆ S) {b : Pt}
    (m : Movable (sites J K p W) b) : Movable (sites J K p S) b := by
  have inc : sites J K p W ⊆ sites J K p S := by
    rintro a ⟨i,w,o⟩
    exact ⟨i,sub w,o⟩
  exact ⟨m.1.mono (fun _ q => ⟨inc q.1,q.2⟩),m.2.mono (fun _ q => ⟨inc q.1,q.2⟩)⟩

theorem NoTies.free (h : NoTies J K p t) (m : AtPlane J K p i x z)
    (n : AtPlane J K p j x y) (ne : z ≠ y)
    (pin : i ∈ pins (signal J K p) t) (ns : s ≠ 0) :
    Free (reframe J s x) K p j (change x s x) y :=
  fun W w => larger inter_subset_right ((Clean.movable h (pinpoint m pin) (near_mark n w)
    ne ns x).resolve_left (pinned_fixed m _ _))

theorem NoTies.unit_frame {q d X u e : ℝ} (r : NoTies J K p t)
    (mb : AtPlane J K p i x z) (mq : AtPlane J K p q X u)
    (mh : AtPlane J K p j x y) (md : AtPlane J K p d x e)
    (pin : i ∈ pins (signal J K p) t) (ne : X ≠ x) (hy : z ≠ y) (he : z ≠ e) :
    let s := (X-x)⁻¹
    let F := reframe J s x
    AtPlane F K p i 0 z ∧ AtPlane F K p q 1 u ∧
    AtPlane F K p j 0 y ∧ AtPlane F K p d 0 e ∧ Free F K p j 0 y ∧ Free F K p d 0 e := by
  have h := sub_ne_zero.mpr ne
  have ns := inv_ne_zero h
  simp only [← show change x (X-x)⁻¹ x = 0 by simp [change],
    ← show change X (X-x)⁻¹ x = 1 by simp [change,h]]
  exact ⟨reframed mb _ _,reframed mq _ _,reframed mh _ _,reframed md _ _,
    r.free mb mh hy pin ns,r.free mb md he pin ns⟩

theorem NoTies.one (h : NoTies J K p t) (m : AtPlane J K p i x z)
    (n : AtPlane J K p j x y) (ne : z ≠ y) (ns : s ≠ 0) :
    Free (reframe J s x) K p i (change x s x) z ∨
    Free (reframe J s x) K p j (change x s x) y := by
  by_contra! bad
  unfold Free at bad
  push Not at bad
  obtain ⟨⟨U,u,nu⟩,⟨V,v,nv⟩⟩ := bad
  rcases Clean.movable h (near_mark m u) (near_mark n v) ne ns x with l | r
  · exact nu (larger inter_subset_right l)
  exact nv (larger inter_subset_right r)

end
end Tame.Level

end
