module

public import Intrexagon.SlopeCaps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x : R3} {v z : Plane} {s t : T} {a b : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {e h : Plane → R3} {l : ℝ} {p q : R3}

def exchange (F : Domain → R3) (m : ℤ) (p : Domain) : R3 :=
  F (azimuth p.2,rim (p.1 + m • azimuth p.2))

theorem exchange_rim (F m s t) :
    exchange F m (s,rim t) = F (t,rim (s + m • t)) := by simp [exchange,azimuth_unit]

theorem exchange_sub : MapsTo (exchange F m) skin (F '' skin) :=
  fun _ _ => mem_image_of_mem F (show (_,rim _) ∈ skin from rim_norm _)

theorem exchange_full (F m) : exchange F m '' skin = F '' skin := by
  refine Subset.antisymm (image_subset_iff.mpr exchange_sub) ?_
  rw [← angles_range]
  rintro _ ⟨⟨s,t⟩,rfl⟩
  exact ⟨(t-m • s,rim s),rim_norm _,by rw [exchange_rim,sub_add_cancel]; rfl⟩

theorem Lining.exchange_inj (t : Lining F) : InjOn (exchange F m) skin := by
  intro p i q j e
  have v := t.inj (rim_norm _).le (rim_norm _).le e
  have a : azimuth p.2 = azimuth q.2 := congrArg (Prod.fst : Domain → T) v
  have b : p.1 + m • azimuth p.2 = q.1 + m • azimuth q.2 :=
    rim_inj (congrArg (Prod.snd : Domain → Plane) v)
  rw [a] at b
  exact Prod.ext (add_right_cancel b)
    ((azimuth_rim (edge_iff.mpr i)).symm.trans ((congrArg rim a).trans (azimuth_rim (edge_iff.mpr j))))

abbrev firstBand (F : Domain → R3) (m : ℤ) := exchange F m ∘ east
abbrev secondBand (F : Domain → R3) (m : ℤ) := exchange F m ∘ west

theorem east_form : Form flank (fun x => ((1-x.1)/4,x.2) : R3 → R3) := by
  have z := Writes.ident flank id
  exact (((Writes.const _ id (1:ℝ)).sub z.fst).mul (1/4)).prod z.snd |>.congr
    fun x _ => Prod.ext (by dsimp; ring) rfl

theorem west_form : Form flank (fun x => ((3+x.1)/4,x.2) : R3 → R3) := by
  have z := Writes.ident flank id
  exact (((Writes.const _ id (3:ℝ)).add z.fst).mul (1/4)).prod z.snd |>.congr
    fun x _ => Prod.ext (by dsimp; ring) rfl

theorem Lining.firstBand_form (t : Lining F) :
    Form flank (firstBand F m) ∧ ContinuousOn (firstBand F m) flank := by
  let j (x : R3) := ((1-x.1)/4,x.2)
  have c : Continuous j := by unfold j; fun_prop
  have i : MapsTo j flank (band 0 (1/2)) := by
    rintro x ⟨a,b⟩
    obtain ⟨⟨l,h⟩,_⟩ := box_iff.mp a
    exact ⟨⟨by dsimp [j]; linarith,by dsimp [j]; linarith⟩,edge_iff.mpr b⟩
  have e : firstBand F m = twistMap F m ∘ j := rfl
  rw [e]
  exact ⟨(t.twist_form (m:=m)).comp east_form i,(t.twist_cont (m:=m)).comp c.continuousOn i⟩

theorem Lining.secondBand_form (t : Lining F) :
    Form flank (secondBand F m) ∧ ContinuousOn (secondBand F m) flank := by
  let j (x : R3) := ((3+x.1)/4,x.2)
  have c : Continuous j := by unfold j; fun_prop
  have i : MapsTo j flank (band (1/2) 1) := by
    rintro x ⟨a,b⟩
    obtain ⟨⟨l,h⟩,_⟩ := box_iff.mp a
    exact ⟨⟨by dsimp [j]; linarith,by dsimp [j]; linarith⟩,edge_iff.mpr b⟩
  have e : secondBand F m = twistMap F m ∘ j := rfl
  rw [e]
  exact ⟨(t.twist_form (m:=m)).comp west_form i,(t.twist_cont (m:=m)).comp c.continuousOn i⟩

theorem Lining.firstBand_fit (t : Lining F) : Fit (firstBand F m) flank (firstBand F m '' flank) :=
  Fit.inclusion t.firstBand_form.2
    (t.exchange_inj.comp (east_fit.inj.mono (fun _ h => h.1)) (fun _ h => h.2))

theorem Lining.secondBand_fit (t : Lining F) : Fit (secondBand F m) flank (secondBand F m '' flank) :=
  Fit.inclusion t.secondBand_form.2
    (t.exchange_inj.comp (west_fit.inj.mono (fun _ h => h.1)) (fun _ h => h.2))

end
end Tame.Subdivision

end
