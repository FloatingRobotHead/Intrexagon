module

public import ArcTriangle
public import SeparatedBands
public import FullSurround

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology Tame.Directions

theorem OpenPairs.trefoil {K : Knot} (h : OpenPairs K) :
    Minor.HasCertificate K := by
  obtain ⟨τ,w,hw,hs,S,R⟩ := h
  let : Nonempty S := R.nonempty.to_subtype
  obtain ⟨x,reg⟩ := R.regular.nonempty
  let a := clock w x.val.1 0
  let c := clock w x.val.1 2
  obtain ⟨L,l,m,n,i,IA,ha,IB,hb,IC,hc,ID,hd,sa,sc,sb,sd,order⟩ :=
    separated_bands (R.complete x x.property)
  obtain ⟨b₁,b₂,_,bn,bs⟩ := exists_Icc_mem_subset_of_mem_nhds hb
  obtain ⟨c₁,c₂,_,cn,cs⟩ := exists_Icc_mem_subset_of_mem_nhds hc
  have sC := R.surrounds x.property reg 3 cn
  have sB : Surrounds K a c (Icc b₁ b₂) := by
    cases i
    · exact R.surrounds x.property reg 2 bn
    · exact R.surrounds x.property reg 5 bn

  let p : FramePair := ⟨(0,2),by decide⟩
  have lift := mem_interior_iff_mem_nhds.mp
    (reg p _ ((hitTime_continuous (!i)).continuousAt.preimage_mem_nhds hd))
  obtain ⟨P,hp,Q,hq,sub⟩ := (mem_nhds_prod_iff (x := a) (y := c)).mp
    (inter_mem lift (((open_surrounds K (Icc c₁ c₂)).inter
      (open_surrounds K (Icc b₁ b₂))).mem_nhds ⟨sC,sB⟩))
  obtain ⟨U,su,ou,au⟩ := mem_nhds_iff.mp (inter_mem ha hp)
  obtain ⟨V,sv,ov,cv⟩ := mem_nhds_iff.mp (inter_mem cn hq)
  have rect (A) (hA : A ∈ U) (C) (hC : C ∈ V) :=
    sub (show (A,C) ∈ P ×ˢ Q from ⟨(su hA).2,(sv hC).2⟩)

  obtain ⟨A,hA,gen⟩ := generic_A (K := K) (V := V) ou ⟨a,au⟩ (by
    rintro W wu ow ⟨A,hA⟩ Z zv oz ⟨C,hC⟩
    obtain ⟨y,hy,e⟩ := (rect A (wu hA) C (zv hC)).1
    have cp : Continuous (fun z : S => pairClock w p z.val.1) :=
      (pairClock_continuous w p).comp continuous_subtype_val.fst
    obtain ⟨z,hz,az,cz⟩ := R.regular.exists_mem_open ((ow.prod oz).preimage cp)
      ⟨⟨y,hy.2⟩,show (pairClock w p ∘ Prod.fst) y ∈ W ×ˢ Z from e.symm ▸ ⟨hA,hC⟩⟩
    exact ⟨_,az,_,cz,R.surrounds z.property hz 3 (oz.mem_nhds cz)⟩)
  have lo (t) (ht : t ∈ Icc c₁ c₂) := (sa A (su hA).1).trans (sc t (cs ht)).1
  obtain ⟨C,hC,G,H,gc,hc,ind,bp,bn⟩ :=
    central_brackets (K := K) (A := A) ov ⟨c,cv⟩ (fun _ h => (sv h).1) L lo
      gen (fun C hC => (rect A hA C hC).2.1)
  obtain ⟨⟨y,⟨hy,ys⟩,e⟩,_,sur⟩ := rect A hA C hC
  have ay : clock w y.1 0 = A := congrArg Prod.fst e
  have cy : clock w y.1 2 = C := congrArg Prod.snd e
  have eq := (R.complete y ys).hit_height (!i)
  rw [ay,cy] at eq
  exact arc_triangle (asc := !i) (fun t ht => ⟨lo t ht,(sc t (cs ht)).2⟩)
    (fun t ht => sb t (bs ht)) (sd _ hy) (sv hC).1 eq
    (fun u hu v hv => order A (su hA).1 u (bs hu) v (cs hv) _ hy) sur gc hc ind bp bn

theorem no_openPairs_continuous {K : Knot} (no : ¬ Minor.HasCertificate K) :
    ¬ OpenPairs K := fun h => no h.trefoil

end Tame.Ray.Box

end
