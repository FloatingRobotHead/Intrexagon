module

public import MovingMarkerScale
public import PicEqSpan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology

def NarrowApprox (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (M : Space)
    (p : Fin 5 → ℝ) (i j : Fin 5) (B : ℝ) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ v ∈ U, v i = p i ∧ v j = p j ∧
    (∀ b, H (K.curve (v b)) = d) ∧ NarrowAt (K.curve ∘ v) M B

end Tame.Triangle

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem five_cover (rev : Bool) (u : Fin 6) :
    ∃ b, K.curve (fiveTimes c.t rev b) = K.curve (c.t u) := by
  have covers : ∀ (r : Bool) (i : Fin 6), ∃ b, fiveIdx r b = if i = 1 then 0 else i := by
    decide
  obtain ⟨b,hb⟩ := covers rev u
  refine ⟨b,?_⟩
  rw [curve_fiveTimes,hb]
  split
  · next e => rw [e,c.collapse]
  · rfl

theorem five_on {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (eqn : A.P = {x | H x = d})
    (rev : Bool) (b : Fin 5) : H (K.curve (fiveTimes c.t rev b)) = d := by
  rw [curve_fiveTimes]
  have h := c.on_plane (fiveIdx rev b)
  rw [eqn] at h
  exact h

open Triangle
variable {B₀ : ℝ}

theorem Lateral.pinned {c : A.Cluster m n E a other} (B : c.Lateral)
    {p : Fin 5 → ℝ} {i j k : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Narrow (K.curve (p 0)) (K.curve (p 1)) (K.curve (p 2)) (K.curve (p 3)) (K.curve (p 4)) B₀) (ord : FiveOrder p)
    (plane : ∀ b, H (K.curve (p b)) = d) (line : ∀ b, B.F (K.curve (p b)) = B.d)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (ac : ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)))
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 p) :
    ∀ᶠ s in 𝓝 (p k), K.curve s ∈ A.P → B.F (K.curve s) ≠ B.d →
    ∃ v ∈ U, v i = p i ∧ v j = p j ∧ v k = s ∧
      (∀ b, H (K.curve (v b)) = d) ∧ NarrowAt (K.curve ∘ v) M B₀ := by
  obtain ⟨n,hn,xn⟩ := B.unit_in_plane eqn
  obtain ⟨D,inj⟩ := line_station K c.l
  have on (b) : K.curve (p b) ∈ A.P := by rw [eqn]; exact plane b
  have mem (b) := B.exact_on _ (on b) (line b)
  have separate {r s : Fin 5} (diff : r ≠ s) : D (K.curve (p r)) ≠ D (K.curve (p s)) :=
    fun e => diff (ord.injective K (inj (mem r) (mem s) e))
  have sep : D (K.curve (p 2) - K.curve (p 0)) ≠ 0 := by
    rw [map_sub]; exact sub_ne_zero.mpr (separate (by decide))
  obtain ⟨h,hi,hj,strict⟩ := lift_narrow (K.curve ∘ p) (B := B₀) (i := i) (j := j)
    pen plane line off hn xn sep (separate ij)
  let Q := fun b => K.curve (p b) + h b • n
  let V := {P : Fin 5 → Space | (∀ b, H (P b)=d) → NarrowAt P M B₀}
  have hv : V ∈ 𝓝 Q := strict.open_in_plane off
  filter_upwards [B.pinned_scale h n hi hj ki kj on line ac U V hu hv] with s pick ins nz
  obtain ⟨r,v,pr,vu,vi,vj,vk,pv,res⟩ := pick ins nz
  have orig (b) : H (K.curve (v b)) = d := by
    have h := pv b
    rw [eqn] at h
    exact h
  exact ⟨v,vu,vi,vj,vk,orig,NarrowAt.undo (P := K.curve ∘ v)
    (X := B.F) (a := B.d) res orig off hn xn pr⟩

theorem narrow_approx {rev : Bool} {i j : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Narrow (K.curve (fiveTimes c.t rev 0)) (K.curve (fiveTimes c.t rev 1)) (K.curve (fiveTimes c.t rev 2)) (K.curve (fiveTimes c.t rev 3)) (K.curve (fiveTimes c.t rev 4)) B₀)
    (ord : Triangle.FiveOrder (fiveTimes c.t rev)) (ij : i ≠ j)
    (hi : K.curve (fiveTimes c.t rev i) = K.curve (c.t (modelToCyclic c.i)))
    (hj : K.curve (fiveTimes c.t rev j) = K.curve (c.t (modelToCyclic c.j))) :
    Triangle.NarrowApprox K H d M (fiveTimes c.t rev) i j B₀ := by
  by_cases exc : c.exception
  case neg =>
    exact fun _ h => ⟨_,mem_of_mem_nhds h,rfl,rfl,c.five_on eqn rev,⟨pen,(c.rank_two (rev:=rev) eqn off ⟨pen.choose⟩ exc).2⟩⟩
  have free := c.free_of_exception exc
  obtain ⟨B⟩ := c.lateral free
  let p := fiveTimes c.t rev
  have line (b) : B.F (K.curve (p b)) = B.d := by
    unfold p; rw [curve_fiveTimes]; exact B.vanishes _
  obtain ⟨k,ki,kj,others⟩ := two_across free (c.five_cover rev) ij hi hj
  have nki : K.curve (p k) ≠ K.curve (c.t (modelToCyclic c.i)) :=
    fun h => ki (ord.injective K (h.trans hi.symm))
  have nkj : K.curve (p k) ≠ K.curve (c.t (modelToCyclic c.j)) :=
    fun h => kj (ord.injective K (h.trans hj.symm))
  have acc := B.one_access free _ (curve_fiveTimes K c.t rev k).symm nki nkj
  intro U hu
  obtain ⟨s,⟨inP,nz⟩,ok⟩ := (acc.and_eventually
    (B.pinned eqn off pen ord (c.five_on eqn rev) line ij ki kj others U hu)).exists
  obtain ⟨v,vu,vi,vj,_,pv,h⟩ := ok inP nz
  exact ⟨v,vu,vi,vj,pv,h⟩

theorem approximable {rev : Bool} {i j : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Triangle.Pentagon (K.curve ∘ fiveTimes c.t rev))
    (ord : Triangle.FiveOrder (fiveTimes c.t rev)) (ij : i ≠ j)
    (hi : K.curve (fiveTimes c.t rev i) = K.curve (c.t (modelToCyclic c.i)))
    (hj : K.curve (fiveTimes c.t rev j) = K.curve (c.t (modelToCyclic c.j))) :
    Triangle.Approximable K H d M (fiveTimes c.t rev) i j := by
  obtain ⟨m⟩ := pen
  obtain ⟨B,lt⟩ := m.exists_bound
  intro U hu
  obtain ⟨v,vu,vi,vj,on,h⟩ := c.narrow_approx (B₀ := B) eqn off ⟨m,lt⟩ ord ij hi hj U hu
  exact ⟨v,vu,vi,vj,on,h.strict⟩

end
end Tame.Ray.Box.ScaleArray.Cluster

end
