module

public import Intrexagon.MarkedTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

open PlaneHull PlaneEngulf
open scoped Classical

def tiles (d : ℝ) (K : Set Z) : Set Z := {x | ∃ i, x ∈ cell d i ∧ (cell d i ∩ K).Nonempty}

variable {d ρ : ℝ} {K B W O : Set Z} {p : Z} {x y : Z}

theorem mesh {i : ℤ × ℤ} (hx : x ∈ cell d i) (hy : y ∈ cell d i) : dist x y ≤ d := by
  have small {a b c : ℝ} (u : a ∈ Icc c (c+d)) (v : b ∈ Icc c (c+d)) : dist a b ≤ d := by
    rw [Real.dist_eq,abs_le]
    obtain ⟨s,t⟩ := u
    obtain ⟨l,h⟩ := v
    constructor <;> linarith
  rw [Prod.dist_eq]
  exact max_le (small hx.1 hy.1) (small hx.2 hy.2)

theorem tiles_cover (pos : 0 < d) (K : Set Z) : K ⊆ tiles d K := by
  intro x m
  obtain ⟨i,k⟩ := cell_cover pos x
  exact ⟨i,k,x,k,m⟩

theorem tiles_near (l : d < ρ) (K : Set Z) : tiles d K ⊆ thickening ρ K := by
  rintro _ ⟨i,m,y,n,h⟩
  exact mem_thickening_iff.mpr ⟨y,h,(mesh m n).trans_lt l⟩

theorem tiles_finite (pos : 0 < d) (cp : IsCompact K) :
    ∃ s : Finset (ℤ × ℤ), tiles d K = ⋃ i ∈ s, cell d i := by
  have v := grid_finite pos cp
  refine ⟨v.toFinset,?_⟩
  ext x
  constructor
  · rintro ⟨i,m,n⟩
    exact mem_iUnion₂.mpr ⟨i,v.mem_toFinset.mpr n,m⟩
  intro m
  obtain ⟨i,h,b⟩ := mem_iUnion₂.mp m
  exact ⟨i,b,v.mem_toFinset.mp h⟩

theorem tiles_compact (pos : 0 < d) (cp : IsCompact K) : IsCompact (tiles d K) := by
  obtain ⟨s,e⟩ := tiles_finite pos cp
  rw [e]
  exact s.isCompact_biUnion fun i _ => cell_compact d i

theorem tiles_connected (pos : 0 < d) (ct : IsConnected K) : IsConnected (tiles d K) := by
  obtain ⟨a,ha⟩ := ct.nonempty
  have ca := tiles_cover pos K
  refine ⟨⟨a,ca ha⟩,isPreconnected_of_forall a ?_⟩
  rintro x ⟨i,hx,hit⟩
  have cv : Convex ℝ (cell d i) := (convex_Icc _ _).prod (convex_Icc _ _)
  exact ⟨cell d i ∪ K,union_subset (fun _ m => ⟨i,m,hit⟩) ca,Or.inr ha,Or.inl hx,
    ((cv.isConnected ⟨x,hx⟩).union hit ct).2⟩

theorem convex_of_mixed (ct : IsConnected K)
    (mix : ∀ x ∈ K, ∀ y ∈ K, (x.1,y.2) ∈ K) : Convex ℝ K := by
  have e : K = (Prod.fst '' K) ×ˢ (Prod.snd '' K) := by
    ext x
    refine ⟨fun m => ⟨⟨x,m,rfl⟩,⟨x,m,rfl⟩⟩,?_⟩
    rintro ⟨⟨u,m,a⟩,⟨v,n,b⟩⟩
    exact (Prod.ext a b : (u.1,v.2) = x) ▸ mix u m v n
  have k := (ct.2.image _ continuous_fst.continuousOn).convex
  have j := (ct.2.image _ continuous_snd.continuousOn).convex
  rw [e]
  exact k.prod j

theorem tiles_square (pos : 0 < d) (p : Z) (nn : 0 ≤ ρ) :
    Convex ℝ (tiles d (closedBall p ρ)) := by
  apply convex_of_mixed (tiles_connected pos ((convex_closedBall _ _).isConnected
    ⟨p,mem_closedBall_self nn⟩))
  rintro x ⟨i,hx,u,a,b⟩ y ⟨j,hy,v,c,g⟩
  refine ⟨(i.1,j.2),⟨hx.1,hy.2⟩,(u.1,v.2),⟨a.1,c.2⟩,?_⟩
  rw [mem_closedBall,Prod.dist_eq,max_le_iff] at b g ⊢
  exact ⟨b.1,g.2⟩

theorem tiles_union (d : ℝ) (K B : Set Z) : tiles d (K ∪ B) = tiles d K ∪ tiles d B := by
  ext x
  constructor
  · rintro ⟨i,m,y,n,a|a⟩
    · exact Or.inl ⟨i,m,y,n,a⟩
    exact Or.inr ⟨i,m,y,n,a⟩
  rintro (⟨i,m,y,n,a⟩|⟨i,m,y,n,a⟩)
  · exact ⟨i,m,y,n,Or.inl a⟩
  exact ⟨i,m,y,n,Or.inr a⟩

theorem tile_tree {D : Set Z} (pos : 0 < d) (k : IsCompact K) (c : IsConnected K)
    (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ) (sub : tiles d K ⊆ D) :
    ∃ s, Tree s ∧ tiles d K ⊆ region s ∧ region s ⊆ D ∧ frontier (region s) ⊆ tiles d K := by
  obtain ⟨q,m⟩ := out.nonempty
  have cl := (tiles_compact pos k).isClosed
  have g := fill_subset cl sub out m
  have c0 := fill_connected cl (tiles_connected pos c) q
  have e := exterior_connected (fun z => m (sub z) : q ∉ tiles d K)
  have cp : IsCompact (fill (tiles d K) q) :=
    isCompact_iff_isClosed_bounded.mpr ⟨fill_closed cl q,bd.subset g⟩
  obtain ⟨t,eq⟩ := tiles_finite pos k
  obtain ⟨j,y⟩ := fill_cells pos t q (by rwa [← eq])
  obtain ⟨s,r,a,b,n,l⟩ := plane_columns pos j
  have h : region s = fill (tiles d K) q := r.trans (y.symm.trans (by rw [eq]))
  refine ⟨s,⟨a,b,n,l,by rwa [h],by rwa [h]⟩,by rw [h]; exact subset_fill _ _,
    by rwa [h],?_⟩
  rw [h,fill,frontier_compl]
  exact (frontier_reached cl.isOpen_compl q).trans (by rw [compl_compl])

theorem evacuate_germs {Y D : Set Z} (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ)
    (op : IsOpen D) (k : IsCompact B) (c : IsConnected B) (sub : B ⊆ D)
    (pos : 0 < ρ) (touch : (B ∩ closedBall p ρ).Nonempty)
    (oo : IsOpen O) (good : closedBall p ρ ⊆ D ∩ O)
    (cl : IsClosed Y) (ex : Y ∩ frontier B ⊆ ball p ρ) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ (∀ x ∉ D, Germ H x) ∧
      ∀ y ∈ Y, H y ∈ O ∨ (y ∉ B ∧ Germ H y) := by
  let V := D ∩ (Yᶜ ∪ interior B ∪ ball p ρ)
  have v : IsOpen V := op.inter ((cl.isOpen_compl.union isOpen_interior).union isOpen_ball)
  have inc : B ⊆ V := by
    intro x m
    refine ⟨sub m,?_⟩
    by_cases y : x ∈ Y
    · by_cases i : x ∈ interior B
      · exact Or.inl (Or.inr i)
      exact Or.inr (ex ⟨y,subset_closure m,i⟩)
    exact Or.inl (Or.inl y)
  let W := closedBall p ρ
  have kw : IsCompact W := isCompact_closedBall _ _
  obtain ⟨a,ap,small⟩ := k.exists_thickening_subset_open v inc
  obtain ⟨b,bp,keep⟩ := kw.exists_thickening_subset_open (op.inter oo) good
  obtain ⟨d,dp,g⟩ := exists_between (lt_min ap bp)
  have old := (tiles_near (lt_min_iff.mp g).1 B).trans small
  have new := (tiles_near (lt_min_iff.mp g).2 W).trans keep
  have full : tiles d (B ∪ W) ⊆ D := by
    rw [tiles_union]
    exact union_subset (fun _ e => (old e).1) (fun _ e => (new e).1)
  have pw := mem_closedBall_self (x := p) pos.le
  have cw := (convex_closedBall p ρ).isConnected ⟨p,pw⟩
  obtain ⟨s,t,i,u,z⟩ := tile_tree dp (k.union kw) (c.union touch cw) bd out full
  rw [tiles_union] at i z
  have tree : B ⊆ region s := (tiles_cover dp B).trans (subset_union_left.trans i)
  have cover := tiles_cover dp W
  have cut : Y ∩ frontier (region s) ⊆ tiles d W := by
    rintro x ⟨y,f⟩
    rcases z f with a|a
    · rcases (old a).2 with (n|b)|w
      · exact (n y).elim
      · exact (f.2 (interior_mono tree b)).elim
      exact cover (ball_subset_closedBall w)
    exact a
  obtain ⟨H,a,g,w⟩ := t.exits (tiles_compact dp kw) (tiles_square dp p pos.le) (cover pw)
    (subset_union_right.trans i) cl cut op u oo (fun _ m => (new m).2)
  exact ⟨H,a,g,fun _ y => (w _ y).imp_right (fun b => ⟨fun e => b.1 (tree e),b.2⟩)⟩

theorem evacuate {Y D : Set Z} (bd : Bornology.IsBounded D) (out : IsConnected Dᶜ)
    (op : IsOpen D) (k : IsCompact B) (c : IsConnected B) (sub : B ⊆ D)
    (pos : 0 < ρ) (touch : (B ∩ closedBall p ρ).Nonempty)
    (oo : IsOpen O) (good : closedBall p ρ ⊆ D ∩ O)
    (cl : IsClosed Y) (ex : Y ∩ frontier B ⊆ ball p ρ) (safe : Y \ B ⊆ O) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ EqOn H id Dᶜ ∧ MapsTo H Y O := by
  obtain ⟨H,a,g,e⟩ := evacuate_germs bd out op k c sub pos touch oo good cl ex
  refine ⟨H,a,fun _ t => (g _ t).here,?_⟩
  intro y m
  rcases e _ m with w|⟨n,r⟩
  · exact w
  rw [r.here]
  exact safe ⟨m,n⟩

end
end Tame.Engulf

end
