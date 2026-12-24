module

public import Intrexagon.HalfDirections

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section

variable {J : Camera} {K : Knot} {p b t : ℝ}

theorem Chosen.often_outside (v : Chosen J K p t) (av : Avoid J K p p)
    (low : LowerFrom J K p t (𝓝[<] t))
    (hit : Across t (HalfB J K p)) (ob : (proj J K p b).2 ≠ 0) :
    ∃ᶠ u in 𝓝[<] t, Chord.front J K p u ∧
      Chord.t (proj J K p b) (proj J K p u) (proj J K p t) ≠ 0 := by
  have live : ∀ᶠ u in 𝓝 t, Chord.front J K p u :=
    ((on_front v.mark).near tendsto_const_nhds tendsto_id).1
  apply frequently_iff.mpr
  intro W w
  obtain ⟨s,st,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem w (mem_nhdsWithin_of_mem_nhds live))
  obtain ⟨i,⟨si,it⟩,⟨e,ez,on⟩,_⟩ := frequently_iff.mp low (Ioo_mem_nhdsLT st)
  obtain ⟨j,⟨ij,jt⟩,_,_,o,_⟩ := hit i it p v.tp
  obtain ⟨u,⟨iu,ut⟩,off⟩ := outside_through av on v.mark ez.ne ij jt o.off ob
    (fun _ h => (sub ⟨si.trans h.1,h.2⟩).2)
  have a := sub (show u ∈ Ioo s t from ⟨si.trans iu,ut⟩)
  exact ⟨u,a.1,a.2,off⟩

theorem Chosen.no_half_backward (v : Chosen J K p t) (av : Avoid J K p p)
    (absent : ¬ Minor.HasCertificate K) (low : LowerFrom J K p t (𝓝[<] t)) :
    ¬ Across t (HalfB J K p) := by
  intro hit
  obtain ⟨a,⟨pa,at'⟩,⟨e,ez,on⟩,f⟩ := frequently_iff.mp low
    (Ioo_mem_nhdsLT (show p-1 < t by linarith only [v.pt]))
  obtain ⟨b,⟨ab,bt⟩,d,⟨td,dp⟩,o⟩ := hit a at' p v.tp
  obtain ⟨u,⟨⟨bu,ut⟩,U,open',fix⟩,live,off⟩ := frequently_iff.mp
    (v.often_outside av low hit o.1.off) (inter_mem (Ioo_mem_nhdsLT bt)
      (mem_nhdsWithin_of_mem_nhds (o.near v)))
  apply absent
  refine interleave ab bt td dp (sub_lt_iff_lt_add.mp pa) (ab.trans bu) ut
    (on_front on) o.1.first live (on_front v.mark) o.1.last
    (by rwa [on_alt on,on_alt v.mark]) o.1.height o.1.same off open' fix
    (Or.inl (full_room v on v.mark ez.ne f ?_))
  rw [Prod.snd_sub,on_proj v.mark,sub_zero]
  exact o.1.off

end
end Tame.Level

end
