module

public import Intrexagon.Consequences.Secant
public import Intrexagon.Consequences.Minors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace IndependentIntrexagon.Direct
open Triangle Hull Set

lemma orient {v : V6} (tr : TrefoilHexagon v) (hit : Hit (v 0) (v 1) (v 2) (v 3) (v 4)) :
    Facts v := by
  obtain ⟨_,⟨t,ht,rfl⟩,i,j,k,hi,hj,hk,n,e⟩ := hit
  obtain ⟨ip,kp,tp,tl,sp⟩ := proper tr ht hi hj hk n e
  let a := i/k
  let u := j/k
  let z := t/k
  let w := (1-t)/k
  have ha := div_pos ip kp
  have hw := div_pos (sub_pos.mpr tl) kp
  have hz := div_pos tp kp
  have nv : Normal (u,z,w,a) := by
    change -(j/k)+t/k+(1-t)/k-i/k=1
    field_simp
    linarith
  have ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2 := by
    have f : k • v 2 = edge (v 3) (v 4) t - (i • v 0 + j • v 1) := by rw [e]; abel
    calc
      _ = k⁻¹ • (edge (v 3) (v 4) t - (i • v 0 + j • v 1)) := by
        simp only [point,u,z,w,a,div_eq_mul_inv,edge]; module
      _ = v 2 := by rw [← f,inv_smul_smul₀ kp.ne']
  have mem : v 5-v 0 ∈ Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} := by
    rw [show Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} = ⊤ from sp]
    exact Submodule.mem_top
  obtain ⟨d,y,x,eq⟩ := Submodule.mem_span_triple.mp mem
  have nd : Normal (-d,x,y,d+x+y-1) := by unfold Normal; dsimp; ring
  have ed : point (v 0) (v 1) (v 3) (v 4) (-d,x,y,d+x+y-1) = v 5 := by
    calc
      _ = v 5 - v 0 + v 0 := by rw [← eq]; simp only [point]; module
      _ = v 5 := sub_add_cancel _ _
  obtain ⟨hb,hc,hu,hr,ht'⟩ := minors tr sp nv nd ev ed ha hw hz
  exact fromFrame (vertices_distinct tr.1) sp nv nd ev ed ha hb hc hw hz hu hr ht'

/-- Every embedded hexagon ambiently isotopic to either torus trefoil
has a four-cut segment, an alternating plane and interior angle sum below 2π. -/
theorem arbitrary_hexagon {v : V6} (tr : TrefoilHexagon v) : Facts v := by
  rcases pierced tr with h|h
  · exact orient tr h
  have r : Hit (v 2) (v 1) (v 0) (v 5) (v 4) := by
    obtain ⟨p,l,a,b,c,ha,hb,hc,n,e⟩ := h
    rw [Lrev] at l
    exact ⟨p,l,c,b,a,hc,hb,ha,by linarith,by rw [e]; abel⟩
  obtain ⟨⟨P,Q,ne,g⟩,⟨H,s,d,c,b,a,f,e⟩,ang⟩ := orient (tr.reverse.rotate 4) r
  refine ⟨⟨P,Q,ne,?_⟩,⟨H,s,b,c,d,e,f,a⟩,?_⟩
  · intro G t nz m
    apply unlabel (h:=fun i => G (v i)-t) (f:=fun i => -(i+4)) _ (g G t nz m)
    right; intro i; simp only [neg_add,zero_add]
  change interiorSix (v 2) (v 1) (v 0) (v 5) (v 4) (v 3) < _ at ang
  unfold interiorSix at ang ⊢
  simp only [EuclideanGeometry.angle_comm] at ang ⊢
  linarith only [ang]

#print axioms arbitrary_hexagon
end IndependentIntrexagon.Direct

end
