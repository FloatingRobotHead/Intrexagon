module

public import Intrexagon.CoatLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {r : ℝ}
    {F : (ℝ × P) ≃ₜ (ℝ × P)} {E : X ≃ₜ (ℝ × P)} {u : ℝ × P}

def pull {Y : Type*} [TopologicalSpace Y] (H : X ≃ₜ Y) (A : Layer (f ∘ H.symm)) :
    Layer f where
  d := A.d ∘ H
  E := (H.trans A.E).trans H.symm
  J z := H.symm (A.J (H z.1,z.2))
  cd := A.cd.comp H.continuous
  pos _ := A.pos _
  c := by
    have m : MapsTo (fun z : X × ℝ => (H z.1,z.2)) (band f (A.d ∘ H)) (band (f ∘ H.symm) A.d) :=
      fun z v => ⟨by simpa using v.1,v.2⟩
    exact H.symm.continuous.comp_continuousOn (A.c.comp
      ((H.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn m)
  inj := by
    intro u i v j e
    have m : (H u.1,u.2) ∈ band (f ∘ H.symm) A.d := ⟨by simpa using i.1,i.2⟩
    have n : (H v.1,v.2) ∈ band (f ∘ H.symm) A.d := ⟨by simpa using j.1,j.2⟩
    obtain ⟨l,t⟩ := Prod.mk.inj (A.inj m n (H.symm.injective e))
    exact Prod.ext (H.injective l) t
  start x t := by
    rw [A.start (H x) (by simpa using t),H.symm_apply_apply]
  finish x t := congrArg H.symm (A.finish (H x) (by simpa using t))
  keeps x t := A.keeps (H x) (by simpa using t)
  keeps_open x t := A.keeps_open (H x) (by simpa using t)
  covers x := by
    have i := A.covers (H x)
    simp only [comp_apply,H.symm_apply_apply] at i
    constructor
    · rintro ⟨u,m,e⟩
      exact i.mp ⟨(H u.1,u.2),⟨by simpa using m.1,m.2⟩,H.symm_apply_eq.mp e⟩
    intro t
    obtain ⟨y,m,e⟩ := i.mpr t
    refine ⟨(H.symm y.1,y.2),⟨m.1,?_⟩,?_⟩
    · simpa only [comp_apply,H.apply_symm_apply] using m.2
    simp only [H.apply_symm_apply,Prod.mk.eta,e,H.symm_apply_apply]

def Oriented (f : X → ℝ) (E : X ≃ₜ ℝ × P) (x : X) :=
  ∀ᶠ y in 𝓝 x, f y = dir (E y).1

theorem Oriented.layer [ProperSpace P] (h : Oriented f E x) (m : f x = 0) :
    ∃ A : Layer f, 0 < A.d x ∧
      ∀ y t, E (A.J (y,t)) = ((E y).1+t,(E y).2) := by
  have j : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by simpa using E.symm.continuous.tendsto (E x)
  have v : ∀ᶠ z in 𝓝 (E x), (f ∘ E.symm) z = dir z.1 := by
    filter_upwards [j.eventually h] with z d
    simpa using d
  obtain ⟨r,w,b⟩ := Metric.mem_nhds_iff.mp v
  obtain ⟨F,p,k⟩ := tent_push w (E x).2
  have u : E x = (0,(E x).2) := Prod.ext
    (by_contra fun n => (dir_ne.mpr n) ((Filter.Eventually.self_of_nhds h).symm.trans m)) rfl
  have l : ∀ y ∈ ball ((0:ℝ),(E x).2) r, (f ∘ E.symm) y = dir y.1 := by
    intro y a
    exact b (by rwa [u])
  refine ⟨pull E (p.layer l),?_,fun y t => E.apply_symm_apply _⟩
  exact sub_pos.mpr ((p.active _).mpr (by rw [← u]; exact mem_ball_self w))

theorem cover (s : IsClosed (skin f)) {D : Set X} (k : IsCompact D)
    (loc : ∀ x ∈ D, ∃ A : Layer f, 0 < A.d x) : ∃ A : Layer f, ∀ x ∈ D, 0 < A.d x := by
  apply k.induction_on (p := fun K => ∃ A : Layer f, ∀ x ∈ K, 0 < A.d x)
  · exact ⟨empty _,fun _ t => (notMem_empty _ t).elim⟩
  · rintro _ _ h ⟨A,t⟩
    exact ⟨A,fun x u => t x (h u)⟩
  · rintro _ _ ⟨A,u⟩ ⟨B,v⟩
    refine ⟨add A B s,?_⟩
    rintro x (m|m)
    · exact add_pos_of_pos_of_nonneg (u x m) (B.pos x)
    exact add_pos_of_nonneg_of_pos (A.pos x) (v x m)
  intro x i
  obtain ⟨A,h⟩ := loc x i
  exact ⟨{y | 0 < A.d y},mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const A.cd).mem_nhds h),A,fun _ u => u⟩

end
end Tame.Coat

end
