module

public import Intrexagon.AngularCoordinates
public import Intrexagon.TypicalViewer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r R : ℝ} {D : Set ℝ}
  {A B T : Pt}
open Graph
open scoped NNReal

structure Persistent (J : Camera) (K : Knot) (t p i j : ℝ) (D : Set ℝ)
    (m : ℝ) (S T : Set ℝ) : Prop where
  nonneg : 0 ≤ m
  left : S ∈ 𝓝 i
  right : T ∈ 𝓝 j
  keep : ∀ᶠ q in 𝓝[D] p, depth J K t q < 0 ∧
    ∀ x ∈ S, ∀ y ∈ T, front J K q x ∧ front J K q y ∧
    alt J K q x < alt J K q y ∧ ConeBound J K q m x y

def Regular (J : Camera) (K : Knot) (D : Set ℝ) (p : ℝ) :=
  ∃ h : p ∈ D, Typical J K (Subtype.val : D → ℝ) ⟨p,h⟩

theorem persistent (g : Regular J K D p) (neg : depth J K t p < 0)
    (bond : Level.Bond J K p i j) (weak : ¬ OrdinaryFull J K p i j) :
    ∃ (a b : ℚ) (m : ℝ) (S T : Set ℝ), (b:ℝ) ≠ 0 ∧
      Persistent (look J a b) K t p i j D m S T := by
  obtain ⟨mp,h⟩ := g
  obtain ⟨a,b,n,nz,bd⟩ := rational_test bond.low bond.high bond.same weak
  obtain ⟨A,B,ia,jb,_,P⟩ := patch_inside (J := look J a b) bond.low bond.high bond.lt.ne univ_mem bd
  let w : D := ⟨p,mp⟩
  have k := h.cone a b n A B P
  have k' : ∀ᶠ q in 𝓝[D] p, BoundOn (look J a b) K q n (times A) (times B) := by
    rw [← map_nhds_subtype_val w]
    exact k
  have r : ∀ᶠ z : ℝ × Marks in 𝓝 (p,i,j), front J K z.1 z.2.1 ∧
      front J K z.1 z.2.2 ∧ alt J K z.1 z.2.1 < alt J K z.1 z.2.2 := by
    have q := continuous_fst.tendsto (p,i,j)
    have u := continuous_snd.tendsto (p,i,j)
    obtain ⟨l,x,_⟩ := bond.low.near q u.fst_nhds
    obtain ⟨r,y,_⟩ := bond.high.near q u.snd_nhds
    filter_upwards [l,r,x.eventually_lt y bond.lt] with a h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
  obtain ⟨Q,mq,R,mr,v⟩ := mem_nhds_prod_iff.mp r
  obtain ⟨S,ms,T,mt,u⟩ := mem_nhds_prod_iff.mp mr
  refine ⟨a,b,n,times A ∩ S,times B ∩ T,nz,by positivity,inter_mem ia ms,inter_mem jb mt,?_⟩
  have nq := ((depth_ct J K t).tendsto p).eventually (gt_mem_nhds neg)
  filter_upwards [k',mem_nhdsWithin_of_mem_nhds mq,nq.filter_mono nhdsWithin_le_nhds]
    with q c m d
  refine ⟨d,?_⟩
  intro x hx y hy
  obtain ⟨f,g,l⟩ := v (show (q,x,y) ∈ Q ×ˢ R from ⟨m,u ⟨hx.2,hy.2⟩⟩)
  exact ⟨f,g,l,by simpa using c x hx.1 y hy.1⟩

end
end Tame.Angle

end
