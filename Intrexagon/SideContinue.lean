module

public import Intrexagon.SideChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Sides
open Set Function Filter Topology Metric
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : (X → ℝ) → X → Prop} {f g : X → ℝ} {U V : Set X} {x : X}

def Reaches (G : (X → ℝ) → X → Prop) (f : X → ℝ) (x : X) : Prop :=
  ∃ U, IsOpen U ∧ Convex ℝ U ∧ (0:X) ∈ U ∧ x ∈ U ∧
    ∃ g, Valid G g U ∧ g =ᶠ[𝓝 0] f

namespace Choices
variable (s : Choices G)
include s

theorem patch (x : X) :
    ∃ U, IsOpen U ∧ Convex ℝ U ∧ x ∈ U ∧ ∃ f, Valid G f U := by
  obtain ⟨f,t⟩ := s.around x
  obtain ⟨r,p,e⟩ := Metric.eventually_nhds_iff.mp t
  exact ⟨_,isOpen_ball,convex_ball x r,mem_ball_self p,f,fun _ m => e (mem_ball.mp m)⟩

theorem advance (o : IsOpen V) (w : Convex ℝ V) (q : Valid G g V)
    {a b : ℝ} (u : 0 ≤ a) (v : 0 ≤ b) (i : a • x ∈ V) (j : b • x ∈ V)
    (r : Reaches G f (a • x)) : Reaches G f (b • x) := by
  obtain ⟨U,k,c,m,n,h,t,e⟩ := r
  obtain ⟨l,d,y⟩ := s.join k o (c.inter w).isPreconnected t q ⟨n,i⟩
  let L := LinearMap.toSpanSingleton ℝ X x
  have cont : Continuous L := continuous_id.smul continuous_const
  have z : L 0 = 0 := map_zero _
  have covers : L '' Icc 0 b ⊆ U ∪ V := by
    rintro _ ⟨a',⟨p,h⟩,rfl⟩
    rcases le_total a' a with left|right
    · have cv := c.linear_preimage L
      apply Or.inl
      exact cv.ordConnected.out (show (0:ℝ) ∈ L ⁻¹' U by rwa [mem_preimage,z])
        (show a ∈ L ⁻¹' U from n) ⟨p,left⟩
    exact Or.inr ((w.linear_preimage L).ordConnected.out (show a ∈ L ⁻¹' V from i)
      (show b ∈ L ⁻¹' V from j) ⟨right,h⟩)
  obtain ⟨δ,hδ,sub⟩ := (isCompact_Icc.image cont).exists_thickening_subset_open (k.union o) covers
  have ins := self_subset_thickening hδ (L '' Icc 0 b)
  refine ⟨_,isOpen_thickening,(convex_Icc _ _).linear_image L |>.thickening _,
    ins ⟨0,left_mem_Icc.mpr v,z⟩,ins ⟨b,right_mem_Icc.mpr v,rfl⟩,l,fun _ m => d _ (sub m),?_⟩
  exact EventuallyEq.trans ((eventually_mem_set.mpr (k.mem_nhds m)).mono fun _ r => y r) e

theorem reach (st : Reaches G f 0) (x : X) : Reaches G f x := by
  let P (a b : ℝ) := Reaches G f (a • x) ↔ Reaches G f (b • x)
  have h (a) (t : a ∈ Icc (0:ℝ) 1) : ∀ᶠ b in 𝓝[Icc (0:ℝ) 1] a, P a b := by
    obtain ⟨V,o,w,i,g,q⟩ := s.patch (a • x)
    have c : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((c.tendsto a) (o.mem_nhds i)),self_mem_nhdsWithin]
      with b m u
    exact ⟨s.advance o w q t.1 u.1 i m,s.advance o w q u.1 t.1 m i⟩
  have r : P 0 1 := isPreconnected_Icc.induction₂ P h
    (fun _ _ _ _ _ _ e d => Iff.trans e d) (fun _ _ _ _ e => Iff.symm e)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [P,zero_smul,one_smul,st,true_iff] using r

theorem global_sign : ∃ f, ∀ x, G f x := by
  obtain ⟨U,c,y,m,f,q⟩ := s.patch 0
  have st : Reaches G f 0 := ⟨U,c,y,m,m,f,q,.rfl⟩
  choose D o v a b g t w using s.reach st
  let h (x) := g x x
  refine ⟨h,fun x => s.change (t x x (b x)) ?_⟩
  filter_upwards [o x |>.mem_nhds (b x)] with z n
  have k := s.through ((v x).inter (v z)).isPreconnected
    (f := g x) (g := g z) (fun _ u => t x _ u.1) (fun _ u => t z _ u.2)
    ⟨a x,a z⟩ ((w x).trans (w z).symm)
  exact k ⟨n,b z⟩

end Choices
end
end Tame.Sides

end
