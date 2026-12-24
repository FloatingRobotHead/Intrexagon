module

public import StrongField
public import ReflectMix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Topology Split Lift
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem correction_scaled (v : FourPoints) (p : ℝ) (q : Model.Point)
    (n : Space) (r : Corrections) (a : ℝ) :
    evalFrame (correctedFrame n (fun i x => a * r i x) v) p q - evalFrame v p q =
      a • (evalFrame (correctedFrame n r v) p q - evalFrame v p q) := by
  simp only [evalFrame_apply,frameMap_apply,correctedFrame,mul_smul,smul_sub,smul_add,smul_comm a]
  abel

theorem shiftFrame_scaled (n : Space) (r : Corrections) (a : ℝ) (i : Bool)
    (x : FrameBase D.τ) (s : ℝ) :
    D.shiftFrame n (fun j y => a * r j y) i x s = a • D.shiftFrame n r i x s :=
  correction_scaled _ _ _ n r a

def mixField (α : FourPoints → ℝ) (G H : Field) (e : ℝ) : Field :=
  fun i v => α v.1 • (e • H i v - G i v)

theorem mixField_hits {n : Space} {r : Corrections} {G F : Field}
    (eg : ∀ i (x : FrameBase D.τ), ∀ s ∈ Icc 0 (lastStation K), G i (vertices K D.w x,s) = D.shiftFrame n r i x s)
    (α : FourPoints → ℝ) (e : ℝ) (z : TestPoint D.τ) (hit : z ∈ D.shifted (mixField α G F e) 1) :
    D.AdjustedHits n (fun i y => α (vertices K D.w z.1) * r i y) F (α (vertices K D.w z.1)*e) z := by
  have eq (i : Bool) (s : ℝ) (hs : s ∈ Icc 0 (lastStation K)) :
      D.moved (mixField α G F e) 1 i z.1 s =
        D.adjustedRay n (fun j y => α (vertices K D.w z.1) * r j y) i z.1 s -
          (α (vertices K D.w z.1)*e) • F i (vertices K D.w z.1,s) := by
    unfold moved adjustedRay mixField
    rw [one_smul,eg _ _ _ hs,D.shiftFrame_scaled,smul_sub,mul_smul]
    abel
  obtain ⟨_,_,_,hr,hb,red,blue,_⟩ := hit
  exact ⟨(eq false _ hr).symm.trans red,(eq true _ hb).symm.trans blue⟩

end
end Tame.Ray.Box.ConeTest

end
