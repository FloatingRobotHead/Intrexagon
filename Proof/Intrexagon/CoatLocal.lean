module

public import Intrexagon.CoatPyramid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {r : ℝ}
    {F : (ℝ × P) ≃ₜ (ℝ × P)} {E : X ≃ₜ (ℝ × P)} {u : ℝ × P}
namespace Push
variable {q : ℝ × P → ℝ} (p : Push a r F)
  (w : ∀ y ∈ ball ((0:ℝ),a) r, q y = dir y.1)
  {y : ℝ × P} {t : ℝ}

def thick (F : (ℝ × P) ≃ₜ (ℝ × P)) (y : ℝ × P) := (F y).1 - y.1

def ray (z : (ℝ × P) × ℝ) : ℝ × P := (z.1.1+z.2,z.1.2)

include p w
omit [NormedSpace ℝ P] in
theorem increasing (y : ℝ × P) : q y ≤ q (F y) := by
  by_cases e : y ∈ ball (0,a) r
  · rw [w y e,w _ (p.stays.mpr e)]
    exact dir_le (p.up _)
  rw [p.fixed e]

omit [NormedSpace ℝ P] p in
theorem central (m : y ∈ ball (0,a) r) (zero : q y = 0) : y.1 = 0 := by
  by_contra h
  exact (dir_ne.mpr h) ((w y m).symm.trans zero)

omit [NormedSpace ℝ P] in
theorem along (zero : q y = 0) (u : 0 < t) (v : t ≤ thick F y) :
    y.1 = 0 ∧ 0 < q (ray (y,t)) ∧ q (F.symm (ray (y,t))) ≤ 0 := by
  have i : y ∈ ball (0,a) r := (p.active _).mp (sub_pos.mp (u.trans_le v))
  have b := central w i zero
  have j := p.stays.mpr i
  rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg (b.ge.trans (p.up _)),
    p.second,max_lt_iff] at j
  have k : ray (y,t) ∈ ball (0,a) r := by
    rw [ray,mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,b,zero_add,abs_of_pos u,max_lt_iff]
    exact ⟨lt_of_le_of_lt (by unfold thick at v; linarith : t ≤ (F y).1) j.1,j.2⟩
  have m : F.symm (ray (y,t)) ∈ ball (0,a) r := p.stays.mp (by rwa [F.apply_symm_apply])
  rw [w _ k,w _ m,show (ray (y,t)).1 = t by simp [ray,b],dir_pos u,dir_nonpos]
  refine ⟨b,zero_lt_one,?_⟩
  by_contra! h
  have s : y.2 = (F.symm (ray (y,t))).2 := by
    rw [← p.second (F.symm _),F.apply_symm_apply]; rfl
  have o := p.mono _ _ s (b.trans_lt h)
  rw [F.apply_symm_apply] at o
  change (F y).1 < y.1 + t at o
  unfold thick at v
  linarith

omit [NormedSpace ℝ P] in
theorem initial (zero : q y = 0) : q (F.symm y) ≤ 0 := by
  simpa only [F.apply_symm_apply,zero] using p.increasing w (F.symm y)

omit [NormedSpace ℝ P] in
theorem covers (y : ℝ × P) :
    y ∈ ray '' band q (thick F) ↔ 0 ≤ q y ∧ q (F.symm y) ≤ 0 := by
  constructor
  · rintro ⟨⟨u,t⟩,⟨m,n,d⟩,rfl⟩
    change 0 ≤ t at n
    rcases n.eq_or_lt with h|h
    · subst t
      simp only [ray,add_zero,Prod.mk.eta]
      exact ⟨m.ge,p.initial w m⟩
    have k := p.along w m h d
    exact ⟨k.2.1.le,k.2.2⟩
  rintro ⟨m,k⟩
  by_cases n : y ∈ ball (0,a) r
  · have t : F.symm y ∈ ball (0,a) r := p.stays.mp (by rwa [F.apply_symm_apply])
    rw [w _ t,dir_nonpos] at k
    rw [w _ n,dir_nonneg] at m
    let v := ((0:ℝ),y.2)
    have i : v ∈ ball (0,a) r := by
      rw [mem_ball,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      rw [mem_ball,Prod.dist_eq,max_lt_iff] at n
      exact n.2
    have o : v.2 = (F.symm y).2 := by rw [← p.second (F.symm _),F.apply_symm_apply]
    have h := p.ordered o.symm k
    rw [F.apply_symm_apply] at h
    refine ⟨(v,y.1),⟨(w _ i).trans dir_zero,m,?_⟩,by simp [ray,v]⟩
    simpa only [thick,v,sub_zero] using h
  rw [show F.symm y = y from F.symm_apply_eq.mpr (p.fixed n).symm] at k
  exact ⟨(y,0),⟨le_antisymm k m,le_rfl,sub_nonneg.mpr (p.up y)⟩,by simp [ray]⟩

omit [NormedSpace ℝ P] in
theorem recovery {z : (ℝ × P) × ℝ} (m : z ∈ band q (thick F)) :
    z.2 = if 0 < q (ray z) then (ray z).1 else 0 := by
  obtain ⟨y,t⟩ := z
  rcases m.2.1.eq_or_lt with e|e
  · change 0 = t at e
    subst t
    have k : q y = 0 := m.1
    simp [ray,k]
  obtain ⟨b,l,_⟩ := p.along w m.1 e m.2.2
  rw [ite_eq_left l]
  change y.1 = 0 at b
  simp [ray,b]

def layer (p : Push a r F) (w : ∀ y ∈ ball ((0:ℝ),a) r, q y = dir y.1) : Layer q where
  d := thick F
  J := ray
  E := F
  cd := F.continuous.fst.sub continuous_fst
  pos u := sub_nonneg.mpr (p.up u)
  c := ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd).continuousOn
  inj := by
    intro x m y n e
    have i : x.2 = y.2 := by rw [p.recovery w m,p.recovery w n,e]
    have k : x.1.1 + x.2 = y.1.1 + y.2 := congrArg Prod.fst e
    rw [i] at k
    have t := congrArg Prod.snd e
    exact Prod.ext (Prod.ext (add_right_cancel k) t) i
  start u _ := by simp [ray]
  finish u _ := by apply Prod.ext; · simp [ray,thick]
                   exact (p.second u).symm
  keeps u m := m.trans (p.increasing w u)
  keeps_open u m := m.trans_le (p.increasing w u)
  covers := p.covers w

end Push
end
end Tame.Coat

end
