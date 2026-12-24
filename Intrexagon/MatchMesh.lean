module

public import Intrexagon.MatchTrim

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Matching
open Function hiding extend
open Set Topology Filter Metric WeakSakuma Banks Poly Subdivision
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b u v t l r ε δ : ℝ}
  {X Y I O L R P Q : Set Sphere} {d e f : Plane → R3} {g k : R3 → Sphere}
  {h j : Sphere → Sphere} {x y : R3} {z : Plane}
open Tame.Cut
variable {D : Set Sphere}
variable {S₁ S₂ : Set Space} {g₁ g₂ : R3 → Sphere}
attribute [local instance] Double.metric
variable {C Z : Set Sphere}
variable {ℬ : Set (Set Sphere)}

def Ready (K : Knot) (a b ε : ℝ) (n : ℕ) :=
  ∀ u v, a ≤ u → u < v → v ≤ b → v-u ≤ (3/4:ℝ)^n * (b-a) → Short K u v ε

def Close (g : R3 → Sphere) (ε : ℝ) (n : ℕ) :=
  ∀ s ∈ spanI, ∀ t ∈ spanI, |s-t| ≤ (1/2:ℝ)^n * 2 → dist (g (ax s)) (g (ax t)) < ε/3

variable {n : ℕ}
theorem Ready.part (p : Ready K a b ε (n+1)) (l : a ≤ u) (r : v ≤ b)
    (m : v-u ≤ 3/4*(b-a)) : Ready K u v ε n := by
  intro x y i j k h
  apply p x y (l.trans i) j (k.trans r)
  rw [pow_succ,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left m (by positivity))

theorem Close.part (p : Close g ε (n+1)) (l : r ∈ spanI)
    (q : ∀ t, k (ax t) = g (ax ((t+r)/2))) : Close k ε n := by
  have m (s) (i : s ∈ spanI) : (s+r)/2 ∈ spanI := by
    constructor <;> linarith [i.1,i.2,l.1,l.2]
  intro s i t j h
  rw [q,q]
  apply p _ (m s i) _ (m t j)
  rw [show (s+r)/2-(t+r)/2 = (s-t)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    pow_succ]
  linarith

theorem ready_close (K : Knot) (a b : ℝ) (p : Model g) (v : 0 < ε) :
    ∃ n, Ready K a b ε n ∧ Close g ε n := by
  obtain ⟨δ,d,h⟩ := short_range K a b v
  have c : ContinuousOn (g ∘ ax) spanI :=
    p.cont.comp (by unfold ax; fun_prop) (fun _ i => ax_mem i)
  obtain ⟨r,t,j⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c) (ε/3) (by positivity)
  have l : Tendsto (fun n : ℕ => (3/4:ℝ)^n * (b-a)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const (b-a)
  have u : Tendsto (fun n : ℕ => (1/2:ℝ)^n * 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (2:ℝ)
  obtain ⟨n,f,k⟩ := ((l.eventually (gt_mem_nhds d)).and (u.eventually (gt_mem_nhds t))).exists
  refine ⟨n,fun x y i e z m => h x y i e z (m.trans_lt f),?_⟩
  intro x i y e m
  exact j _ i _ e (by rw [Real.dist_eq]; exact m.trans_lt k)

theorem Frame.depth (c : ∀ t, View.BoxAt K t) (no : ¬ Minor.HasCertificate K) (v : 0 < ε)
    (p : Frame K H S I O a b g h) (s : Ready K a b ε n) (l : Close g ε n) :
    Refine K (closure I) (g '' box) (arc K a b) (g '' axis) (surface S) h {closure I} ε := by
  induction n generalizing H S I O a b g h with
  | zero =>
    have r := s a b le_rfl p.cell.lt le_rfl (by simp)
    have u : Thin ε g := by
      intro x i y j
      apply l _ i _ j
      rw [abs_le,pow_zero,one_mul]
      constructor <;> linarith [i.1,i.2,j.1,j.2]
    exact p.trim c no v r u
  | succ n ih =>
    obtain ⟨J,S₁,S₂,L,R,P,Q,t,w,d⟩ := divide p.cell c
    obtain ⟨G,j,left,right,total,keep,axis_eq⟩ := d.frames p
    have r := ih left (s.part le_rfl d.right.lt.le d.bound₁)
      (l.part (r:=-1) (by norm_num [spanI]) (by
        intro x
        rw [← sub_eq_add_neg]
        exact axis_eq _))
    have q := ih right (s.part d.left.lt.le le_rfl d.bound₂)
      (l.part (r:=1) (by norm_num [spanI]) (by
        intro x
        rw [comp_apply,show (hi ∘ rev) (ax x) = ax ((x+1)/2) by
          refine Prod.ext ?_ rfl; dsimp [hi,rev,ax]; ring,axis_eq]))
    have target : (G ∘ lo) '' box ∪ (G ∘ hi ∘ rev) '' box = g '' box := by
      rw [← left.total.image,← right.total.image,← image_union,d.cover,total.image]
    have marked : (G ∘ lo) '' axis ∪ (G ∘ hi ∘ rev) '' axis = g '' axis := by
      rw [image_comp,image_comp,image_comp,rev_axis,←image_union,cover_axis,axis,image_image,image_image]
      exact image_congr fun _ _ => axis_eq _
    have joined := Refine.join (.active left) (.active right)
      (by rw [d.cover,target]; exact total) d.seam d.old r q
    have cover : arc K a t ∪ arc K t b = arc K a b := by
      rw [arc,arc,← image_union,Icc_union_Icc_eq_Icc d.left.lt.le d.right.lt.le]
    rw [d.cover,target,marked,cover] at joined
    obtain ⟨f,ℬ,z,v⟩ := joined
    exact refine_one p.total z (v.keep.trans keep) v.small

theorem Frame.refine (p : Frame K H S I O a b g h)
    (c : ∀ t, View.BoxAt K t) (no : ¬ Minor.HasCertificate K) (v : 0 < ε) :
    Refine K (closure I) (g '' box) (arc K a b) (g '' axis) (surface S) h {closure I} ε := by
  obtain ⟨n,s,l⟩ := ready_close K a b p.model v
  exact p.depth c no v s l

theorem Assembly.refine (p : Assembly K X Y C D Z h ℬ)
    (c : ∀ t, View.BoxAt K t) (no : ¬ Minor.HasCertificate K) (v : 0 < ε) :
    Refine K X Y C D Z h ℬ ε := by
  induction p with
  | active p => exact p.refine c no v
  | frozen u p =>
    exact ⟨_,_,.frozen u p,(fun _ _ => rfl),Fine.points _ _ v,fun _ m => ⟨_,m,Subset.rfl,Subset.rfl⟩⟩
  | join p q m i z a b => exact Refine.join p q m i z a b

end
end Tame.Matching

end
