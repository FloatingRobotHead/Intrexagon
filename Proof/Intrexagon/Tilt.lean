module

public import Intrexagon.Flip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Horizontal
open Filter Topology Set
noncomputable section

variable {V A B C D : Set Pt} {a b c d s e h : ℝ}

theorem Pivot.choose (v : Pivot V) (m : Movable A (0,a)) (ph : 0 < h)
    {P : Pt × ℝ → Prop} (p : ∀ᶠ y in 𝓝 ((0,a), (0:ℝ)), P y) :
    ∃ y ∈ A, 0 < y.1 ∧ ∃ e, (y.1/h,e) ∈ V ∧ P (y,e) := by
  obtain ⟨U,u,W,w,sub⟩ := mem_nhds_prod_iff.mp p
  have ht : Tendsto (fun y : Pt => y.1/h) (𝓝 (0,a)) (𝓝 0) := by
    simpa using (continuous_fst.tendsto ((0,a) : Pt)).div_const h
  have reach := ht.eventually (eventually_nhdsWithin_iff.mp (v.right W w))
  obtain ⟨y,⟨ym,yp⟩,yu,r⟩ := (m.2.and_eventually ((eventually_mem_set.mpr u).and reach)).exists
  obtain ⟨e,ew,ev⟩ := r (div_pos yp ph)
  exact ⟨y,ym,yp,e,ev,sub ⟨yu,ew⟩⟩

def enlarge (s : ℝ) (x : Pt) : Pt := (s*x.1,x.2)

private theorem scale_prec {a b : Pt} (ps : 0 < s) (h : precedes (1,e) a b) :
    precedes (s,e) (enlarge s a) (enlarge s b) := by
  simpa [precedes,enlarge,den,num,← mul_add,mul_assoc] using mul_lt_mul_of_pos_left h ps

private theorem scale_order {a b c d : Pt} (ps : 0 < s) (o : Order (1,e) a b c d) :
    Order (s,e) (enlarge s a) (enlarge s b) (enlarge s c) (enlarge s d) :=
  ⟨o.pa,o.pb,o.pc,o.pd,scale_prec ps o.db,scale_prec ps o.ba,scale_prec ps o.ac⟩

private theorem tilted (v : Pivot V) (m : Movable A (0,a)) (db : d < b)
    (bc : b < c) (ac : a < c) :
    ∃ t ∈ V, ∃ x ∈ A, Order t x (0,b) (0,c) (0,d) ∧ area (0,c) (0,d) x < 0 := by
  obtain ⟨h,lo,hi⟩ := exists_between (show max 0 (b-a) < c-a by
    rw [max_lt_iff]; constructor <;> linarith only [bc,ac])
  obtain ⟨ph,bh⟩ := max_lt_iff.mp lo
  have ord : Order (1,0) (h,a) (0,b) (0,c) (0,d) := by
    constructor <;> simp [precedes,num,den] <;> linarith only [db,bh,hi]
  have lim : ∀ᶠ y in 𝓝 (((0,a) : Pt),(0:ℝ)), Order (1,y.2) (h,y.1.2) (0,b) (0,c) (0,d) := by
    exact ord.lim (tendsto_const_nhds.prodMk_nhds tendsto_id.snd_nhds)
      (tendsto_const_nhds.prodMk_nhds tendsto_id.fst_nhds.snd_nhds)
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  obtain ⟨x,hx,px,e,ev,oy⟩ := v.choose m ph lim
  refine ⟨_,ev,x,hx,?_,?_⟩
  · simpa [enlarge,div_mul_cancel₀ _ ph.ne'] using
      scale_order (div_pos px ph) oy
  · simpa [area] using mul_pos px (sub_pos.mpr (db.trans bc))

theorem pivot_left (v : Pivot V) (ma : Movable A (0,a)) (bb : (0,b) ∈ B) (cc : (0,c) ∈ C)
    (dd : (0,d) ∈ D) (m : Movable B (0,b) ∨ Movable D (0,d))
    (db : d < b) (bc : b < c) (ac : a < c) : Solved V A B C D := by
  obtain ⟨t,ht,x,hx,o,lo⟩ := tilted v ma db bc ac
  rcases m with mb | md
  · have lim : ∀ᶠ y in 𝓝 ((0,b) : Pt), Order t x y (0,c) (0,d) :=
      o.lim tendsto_const_nhds tendsto_const_nhds tendsto_id
        tendsto_const_nhds tendsto_const_nhds
    obtain ⟨y,⟨hy,ny⟩,oy⟩ := (mb.1.and_eventually lim).exists
    refine ⟨t,ht,x,hx,y,hy,_,cc,_,dd,oy,lo,?_⟩
    simpa [area] using mul_neg_of_neg_of_pos ny (sub_pos.mpr (db.trans bc))
  · have lim : ∀ᶠ y in 𝓝 ((0,d) : Pt), Order t x (0,b) (0,c) y ∧ area (0,c) y x < 0 :=
      (o.lim tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
        tendsto_const_nhds tendsto_id).and
      ((area_lim tendsto_const_nhds tendsto_id tendsto_const_nhds).eventually (gt_mem_nhds lo))
    obtain ⟨y,⟨hy,py⟩,oy,low⟩ := (md.2.and_eventually lim).exists
    refine ⟨t,ht,x,hx,_,bb,_,cc,y,hy,oy,low,?_⟩
    change 0 < y.1 at py
    simp only [area]
    linarith only [mul_pos py (sub_pos.mpr bc)]

end
end Tame.Horizontal

end
