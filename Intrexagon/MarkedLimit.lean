module

public import Intrexagon.MarkedShift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
variable [ProperSpace U] [ProperSpace V]

def correction (L T : U ≃ₜ U) := ((L.trans T.symm).trans L.symm).trans T

omit [NormedSpace ℝ U] [ProperSpace U] in
theorem correction_support {K D : Set U} {L T : U ≃ₜ U} (u : EqOn L id Kᶜ)
    (k : K ⊆ D) (b : MapsTo T K D) : EqOn (correction L T) id Dᶜ := by
  intro x m
  have n : T.symm x ∉ K := fun q => m (by simpa using b q)
  have y : L.symm (T.symm x) = T.symm x := L.symm_apply_eq.mpr (u n).symm
  change T (L.symm (T.symm (L x))) = x
  rw [show L x = x from u (fun e => m (k e)),y,T.apply_symm_apply]

omit [NormedSpace ℝ U] in
theorem correction_tendsto (L : U ≃ₜ U) {T : ℕ → U ≃ₜ U}
    (h : Tendsto T atTop (𝓝 (Homeomorph.refl U))) :
    Tendsto (fun n => correction L (T n)) atTop (𝓝 (Homeomorph.refl U)) := by
  have t := hcomp (hcomp (hcomp (hconst L) (hsymm h)) (hconst L.symm)) h
  change Tendsto _ _ (𝓝 (L.trans L.symm)) at t
  rwa [L.self_trans_symm] at t

theorem Marked.limit (s : Settles F f)
    (ct : Tendsto (fun n => pair (F n)) atTop (𝓝 (pair f)))
    (m : ∀ n, Made (F n)) (all : ∀ n, Marked (F n)) : Marked f := by
  intro A a ne D o i S cp O op check Q q
  obtain ⟨L,K,l,k,b,v,p⟩ := s.shift a o i
  let T n := f.trans (F n).symm
  have t : Tendsto F atTop (𝓝 f) := pair_conv.mpr ct
  have u : Tendsto T atTop (𝓝 (Homeomorph.refl _)) := by
    rw [← f.self_trans_symm]
    exact hcomp (hconst f) (hsymm t)
  let G := fun n => (correction L (T n)).trans (F n)
  have cg : Tendsto G atTop (𝓝 f) := hcomp (correction_tendsto L u) t
  have graph : ∀ᶠ n in atTop, CheckGraph (G n) S A O ∧ EqOn (G n) f A := by
    apply check.replace cp op (pair_conv.mp cg).fst_nhds a
    intro x hx
    obtain ⟨E,e,r⟩ := p x hx
    refine ⟨L ⁻¹' E,L.continuous.continuousAt.preimage_mem_nhds e,?_⟩
    filter_upwards [r] with n hn y hy
    change F n ((F n).symm (f (L.symm (f.symm (F n (L y)))))) = f y
    rw [hn (show L y ∈ E from hy),f.symm_apply_apply,L.symm_apply_apply,(F n).apply_symm_apply]
  have xn : ∀ᶠ n in atTop, F n ∈ interior Q :=
    t.eventually (isOpen_interior.eventually_mem (mem_interior_iff_mem_nhds.mpr q))
  obtain ⟨n,bn,x,gg,j⟩ := ((hmaps u k o (show MapsTo (Homeomorph.refl U) K D from b)).and
    (xn.and graph)).exists
  let B := correction L (T n)
  have z : EqOn B id Dᶜ := correction_support v b bn
  have qT : Made (T n) := (Made.limit m ct s).trans (m n).symm
  have qB : Made B := ((l.trans qT.symm).trans l.symm).trans qT
  let O' := (fun p : U × V => (B.symm p.1,p.2)) ⁻¹' O
  have o' : IsOpen O' := op.preimage ((B.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨P,C,w,g,rp,z',gg',l'⟩ := all n _ (a.image B) (ne.image B) D o (image_subset_iff.mpr
    fun _ t => fixed_outside z (i t)) _ (cp.image B.continuous) _ o' (check_pull.mpr gg)
    Q (mem_interior_iff_mem_nhds.mp x)
  refine ⟨P,B.trans C,w,qB.trans g,rp,fun x hx => ?_,(check_pull (T := B) (g := C.trans P)).mp gg',fun x hx => ?_⟩
  · rw [Homeomorph.trans_apply,show B x = x from z hx]
    exact z' hx
  exact (l' (mem_image_of_mem B hx)).trans (j hx)

end
end Tame.PL

end
