module

public import Intrexagon.RingWindows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V K L : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}
variable {O X Y : Set R3}

def Patch (S X : Set R3) (x : R3) (d e : Plane → R3) :=
  Divide S d e ∧ x ∈ face d ∧ panel d ⊆ X

theorem patch (p : Round S) (m : x ∈ S) (n : X ∈ 𝓝 x) : ∃ d e, Patch S X x d e := by
  obtain ⟨E,k,j,l⟩ := p.chart m
  let G (z : Plane) := E.symm (0,z)
  have cg : Continuous G := E.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have z0 : G 0 = x := E.symm_apply_eq.mpr j.symm
  have lift : Tendsto G (𝓝 0) (𝓝 x) := z0 ▸ cg.tendsto 0
  have near : ∀ᶠ w in 𝓝 (0:Plane), G w ∈ S ∩ X := by
    filter_upwards [lift.eventually l,lift n] with z i t
    exact ⟨i.mpr (by simp only [G,E.apply_symm_apply]),t⟩
  obtain ⟨r,h,t⟩ := Metric.mem_nhds_iff.mp near
  let M (z : Plane) : R3 := (0,(r/2) • z)
  let d := E.symm ∘ M
  have a : MapsTo d slab (S ∩ X) := by
    intro z i
    refine t (show (r/2) • z ∈ ball (0:Plane) r from ?_)
    rw [mem_ball,dist_zero_right,norm_smul_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ r/2) i).trans_lt (half_lt_self h)
  have c : Continuous M := continuous_const.prodMk (continuous_const_smul _)
  have r0 : r/2 ≠ 0 := by positivity
  have m0 : Form slab M := (Writes.const _ _ _).prod ((Writes.ident _ _).smul _)
  have q : Disk d :=
    ⟨(E.symm.continuous.comp c).continuousOn,fun _ _ _ _ e =>
      (smul_right_inj r0).mp (congrArg Prod.snd (E.symm.injective e)),
      Form.comp (f := E.symm) (y := M) (show Form (M '' slab) E.symm from k.2 _ (slab_compact.image c)) m0
        (mapsTo_image M slab)⟩
  obtain ⟨e,b,y⟩ := p.other q ((a.image_subset).trans inter_subset_left)
  exact ⟨d,e,⟨b,y⟩,⟨0,zero_inner,by simpa only [d,M,comp_apply,smul_zero] using z0⟩,
    a.image_subset.trans inter_subset_right⟩

structure Port (S V X : Set R3) (x y : R3) (d e : Plane → R3) : Prop where
  div : Divide S d e
  left : x ∈ face d
  right : y ∈ face e
  inside : panel d ⊆ X ∩ V

theorem Port.keep (p : Port S V X x y d e) (q : Divide S a b) (k : seam a ⊆ face d)
    (m : y ∈ face b) : panel a ⊆ X ∩ V := (p.div.smaller q k p.right m).trans ((face_sub _).trans p.inside)

theorem Port.close (p : Port S V X x y d e) (h : Essential S C x y) (s : Through K S x y)
    (g : Rings (S ∩ T) C) (z : Disjoint (S ∩ T) K) (l : L ∈ C) (k : L ⊆ face d) :
    ∃ a, Disk a ∧ seam a = L ∧ panel a ⊆ X ∩ V ∧ panel a ⊆ S ∧ x ∈ face a := by
  obtain ⟨a,b,q,m,n⟩ := divide_off s.round (g.loops _ l) ((g.sub l).trans inter_subset_left)
    s.last.sheet (fun i => disjoint_left.mp p.div.dis (k i) p.right)
  refine ⟨a,q.a,m,p.keep q (m.subset.trans k) n,q.left,?_⟩
  exact h.sides s q (m.symm ▸ l) (z.mono_left (m.subset.trans (g.sub l))) n

theorem Windows.ports (w : Windows S O V X Y) (s : Through K S x y)
    (z : IsOpen V) (p : x ∈ X ∩ V) (q : y ∈ Y ∩ V) :
    ∃ d e a b, Port S V X x y d e ∧ Port S V Y y x a b := by
  obtain ⟨d,e,f,r,i⟩ := patch s.round s.first.sheet ((w.left.inter z).mem_nhds p)
  obtain ⟨a,b,g,t,j⟩ := patch s.round s.last.sheet ((w.right.inter z).mem_nhds q)
  exact ⟨d,e,a,b,⟨f,r,f.symm.out s.last.sheet (fun n => disjoint_left.mp w.sep (i n).1 q.1),i⟩,
    ⟨g,t,g.symm.out s.first.sheet (fun n => disjoint_left.mp w.sep p.1 (j n).1),j⟩⟩

theorem Windows.room (w : Windows S O V X Y) (p : Port S V X x y d e) (q : Port S V Y y x a b)
    (m : S ∩ U ⊆ face d ∪ face a) : Room S (S ∩ U) V x y := by
  intro u v f h i j
  have s := h.trans m
  have t := s.trans (union_subset_union
    ((face_sub _).trans (p.inside.trans inter_subset_left))
    ((face_sub _).trans (q.inside.trans inter_subset_left)))
  rcases (loop_connected f.a.loop).subset_or_subset w.left w.right w.sep t with b|b
  · exact (p.keep f (fun _ z => (s z).resolve_right fun y =>
      disjoint_left.mp w.sep (b z) (q.inside (face_sub _ y)).1) j).trans inter_subset_right
  exact (q.keep f (fun _ z => (s z).resolve_left fun y =>
    disjoint_left.mp w.sep (p.inside (face_sub _ y)).1 (b z)) i).trans inter_subset_right

end
end Tame.Cut

end
