module

public import Intrexagon.SquareClip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k l : ℝ} {F G : Plane ≃ₜ Plane} {f g : Plane → ℝ}
variable {u v : Plane → Plane}

def Germ (p : Plane) (u : Plane → Plane) :=
  ∃ F : Plane ≃ₜ Plane, Act F ∧ F =ᶠ[𝓝 p] u

theorem Germ.congr (h : Germ p u) (e : ∀ z, u z = v z) : Germ p v :=
  funext e ▸ h

theorem Germ.comp (h : Germ (u p) v) (i : Germ p u) : Germ p (v ∘ u) := by
  obtain ⟨F,b,k⟩ := i
  obtain ⟨G,d,l⟩ := h
  have e : Tendsto F (𝓝 p) (𝓝 (u p)) := k.eq_of_nhds ▸ F.continuous.tendsto p
  refine ⟨_,d.comp b,?_⟩
  filter_upwards [k,e.eventually l] with z t h
  exact h.trans (congrArg v t)

theorem Germ.zero (h : Germ 0 v) (i : Germ 0 u) (e : u 0 = 0) : Germ 0 (v ∘ u) :=
  Germ.comp (e.symm ▸ h) i

theorem Germ.other (h : Germ p u) : Germ (turn p) (turn ∘ u ∘ turn) := by
  obtain ⟨F,b,t⟩ := h
  refine ⟨_,b.other,?_⟩
  have k : Tendsto turn (𝓝 (turn p)) (𝓝 p) := turn.continuous.tendsto _
  filter_upwards [k.eventually t] with y e
  exact congrArg turn e

theorem elementary (h : 0 < a) (b c : ℝ) (i : p.1 = 0) (j : |p.2| < 1)
    (t : |b*p.2+c| < 1) :
    Germ p (fun z => (a*z.1+b*z.2+c,z.2)) := by
  obtain ⟨k,g,l⟩ := exists_between t
  have m := (abs_nonneg _).trans_lt g
  let w := k/(1-|p.2|)
  have u : 0 < w := div_pos m (sub_pos.mpr j)
  obtain ⟨F,q,e⟩ := clip m.le l u.le h b c
  have r : room k w p = k := by
    unfold w
    rw [room,div_mul_cancel₀ _ (sub_pos.mpr j).ne',i,abs_zero,sub_zero,mul_one,min_self,max_eq_right m.le]
  have f : Continuous (fun z : Plane => |a*z.1+b*z.2+c-z.1|) := by fun_prop
  have b0 := (isOpen_lt f (room_cont k w)).mem_nhds
    (show p ∈ {z : Plane | |a*z.1+b*z.2+c-z.1| < room k w z} by
      simp only [mem_ofPred_eq,i,mul_zero,zero_add,sub_zero,r]; exact g)
  exact ⟨F,q,(eventually_mem_set.mpr b0).mono fun z p => e z (le_of_lt p)⟩

theorem move (m : p ∈ Poly.inner) : Germ 0 (fun x => p+x) := by
  rw [inner_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at m
  have h : Germ 0 (fun z : Plane => (p.1+z.1,z.2)) := by
    exact (elementary (p := 0) one_pos 0 p.1 rfl (by simp) (by simpa using m.1)).congr
      fun z => Prod.ext (by dsimp; ring) rfl
  have i : Germ (0,p.1) (fun z : Plane => (p.2+z.1,z.2)) := by
    exact (elementary (p := (0,p.1)) one_pos 0 p.2 rfl m.1 (by simpa using m.2)).congr
      fun z => Prod.ext (by dsimp; ring) rfl
  have t : Germ (p.1+(0:Plane).1,(0:Plane).2) (turn ∘ (fun z : Plane => (p.2+z.1,z.2)) ∘ turn) := by
    rw [Prod.fst_zero,add_zero]
    exact i.other
  exact (t.comp (u := fun z : Plane => (p.1+z.1,z.2)) h).congr fun _ => rfl

def shear (b : ℝ) (z : Plane) : Plane := (z.1+b*z.2,z.2)
def raise (b : ℝ) (z : Plane) : Plane := (z.1,z.2+b*z.1)

theorem shear_ok (b : ℝ) : Germ 0 (shear b) :=
  (elementary (p := 0) one_pos b 0 rfl (by simp) (by simp)).congr
    fun z => Prod.ext (by simp [shear]) rfl
theorem raise_ok (b : ℝ) : Germ 0 (raise b) := (shear_ok b).other
theorem scale_ok (h : 0 < a) : Germ 0 (fun z : Plane => (z.1,a*z.2)) := by
  have k : Germ 0 (fun z : Plane => (a*z.1,z.2)) :=
    (elementary (p := 0) h 0 0 rfl (by simp) (by simp)).congr
      fun z => Prod.ext (by simp) rfl
  exact k.other

end
end Tame.Square

end
