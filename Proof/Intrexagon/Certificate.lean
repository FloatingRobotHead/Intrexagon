module

public import Intrexagon.Cone
public import Intrexagon.Grid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section

def CertifiedGrid (K : Knot) (n : ℕ) : Prop :=
  ∃ j : Fin 6 → Fin n, StrictMono j ∧
    Certified (fun i => K.curve ((j i).val / (n : ℝ)))

variable {v : Fin 6 → Space} {K : Knot} {n : ℕ}

theorem rotate (h : TrefoilHexagon v) (k : Fin 6) : TrefoilHexagon (shift v k) := by
  obtain ⟨emb,m,iso⟩ := h
  refine ⟨?_,m,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ e
    have same : polygonMap v (i+k,s) = polygonMap v (j+k,t) := by
      simpa [polygonMap,shift,add_right_comm] using e
    have eq := emb same
    exact Prod.ext (add_right_cancel (show i+k=j+k from congrArg Prod.fst eq))
      (show s=t from congrArg Prod.snd eq)
  · unfold shift
    rwa [polygon_range_rotate]

theorem Certified.trefoil (h : Certified v) : TrefoilHexagon v := by
  rcases h with a|a
  · exact a.trefoil
  have b := Tame.Minor.rotate (a.trefoil) (-1)
  have rev : shift (shift v 1) (-1) = v := by
    funext i
    simp [shift, add_assoc]
  rwa [rev] at b

theorem HasCertificate.inscribed (h : HasCertificate K) : HasTrefoilHexagon K := by
  obtain ⟨t,s,m,c⟩ := h
  exact ⟨t,s,m,c.trefoil⟩

theorem HasCertificate.grids (h : HasCertificate K) :
    ∀ᶠ n : ℕ in atTop, CertifiedGrid K n := by
  obtain ⟨t,s,mem,tre⟩ := h
  exact grids_of_stable s mem tre.stable

theorem HasCertificate.dyadic (h : HasCertificate K) :
    ∀ᶠ m : ℕ in atTop, CertifiedGrid K (2^m) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually h.grids

end
end Tame.Minor

end
