module

public import Intrexagon.ChosenView

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

variable {K : Knot} {t : ℝ} {I C : Set ℝ}

theorem planar_family (w : View.Window K t I) (pl : View.Planar K t I) (v : View.ViewSet K I C) :
    ∃ J, Family J K t C := by
  obtain ⟨Y,ny,all⟩ := pl
  obtain ⟨p,pc⟩ := v.filled
  obtain ⟨q,⟨_,qc⟩,nq⟩ := v.off univ isOpen_univ ⟨p,mem_univ _,pc⟩
    (K.curve p) (ray K p t)
  have off : ray K p q ∉ Submodule.span ℝ {ray K p t} := nq
  have ne : ray K p q ≠ 0 := by rintro e; exact off (e ▸ Submodule.zero_mem _)
  have ind : ray K p t ∉ Submodule.span ℝ {ray K p q} := by
    intro hit
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp hit
    have nz := (View.ray_ne (w.sub (v.inside pc)) K).symm
    have na : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at eq
      exact nz (by simp [View.ray,← sub_eq_zero.mp
        (show K.curve t - K.curve p = 0 from eq.symm)])
    exact off (Submodule.mem_span_singleton.mpr ⟨a⁻¹,by rw [← eq,inv_smul_smul₀ na]⟩)
  have plane (i) (u : i ∈ I) : Y (K.curve i) = Y (K.curve t) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact all _ u)
  have yv : Y (ray K p t) = 0 := by simp [ray,plane p (v.inside pc)]
  have yn : Y (ray K p q) = 0 := by simp [ray,plane p (v.inside pc),plane q (v.inside qc)]
  obtain ⟨J,h,one,_,_,f⟩ := choose_camera ne ind yv yn ny
  refine ⟨J,f,v.cp,v.inside.trans w.sub,?_,⟨p,pc,one.symm ▸ one_pos⟩,?_⟩
  · intro i ic
    filter_upwards [w.opened.mem_nhds (v.inside ic)] with j hj
    rw [signal,Function.comp_apply,h]
    exact all _ hj
  exact f.miss (p := t) v (fun i ic => by rw [h,plane i (v.inside ic)])

theorem interval_off {a b : ℝ} (ab : a < b) (f : ℝ → ℝ) (inj : InjOn f (Icc a b)) :
    Dense {p : Icc a b | f p ≠ 0} := by
  letI : Nontrivial (Icc a b) :=
    ⟨⟨⟨a,left_mem_Icc.mpr ab.le⟩,⟨b,right_mem_Icc.mpr ab.le⟩,fun e => ab.ne (congrArg Subtype.val e)⟩⟩
  intro x
  by_cases h : f x = 0
  · refine closure_mono ?_ (dense_compl_singleton x x)
    intro y hy e
    exact hy (Subtype.ext (inj y.property x.property (e.trans h.symm)))
  exact subset_closure h

def Parallel (J : Camera) (K : Knot) (C : Set ℝ) :=
  ∀ p ∈ C, ∀ᶠ u in 𝓝 p, J.L (ray K p u) = 0

theorem interval_family (w : View.Window K t I) (l : View.StraightViewer K t I) :
    ∃ J C, C ⊆ I ∧ Family J K t C ∧ Parallel J K C ∧
      ∃ a b : ℝ, a < b ∧ C = Icc a b := by
  obtain ⟨a,b,A,n,ab,sub,off,line⟩ := l
  obtain ⟨c,ac,cb⟩ := exists_between ab
  obtain ⟨d,cd,db⟩ := exists_between cb
  have inc : Icc c d ⊆ Ioo a b := Icc_subset_Ioo ac db
  have ct : c ∈ Ioo a b := ⟨ac,cb⟩
  have dt : d ∈ Ioo a b := ⟨ac.trans cd,db⟩
  have ne : n ≠ 0 := by
    rintro rfl
    have eq (u) (m : u ∈ Ioo a b) : K.curve u = A := by
      simpa [Ray.axisLine,sub_eq_zero] using line u m
    exact cd.ne (View.self_inj K t (w.sub (sub ct)) (w.sub (sub dt)) ((eq _ ct).trans (eq _ dt).symm))
  obtain ⟨Y,yv,yn,ny⟩ := normal_two (K.curve t-A) n
  obtain ⟨J,h,one,ln,_,f⟩ := choose_camera ne
    (show K.curve t-A ∉ Submodule.span ℝ {n} from off) yv yn ny
  have on (u) (m : u ∈ Ioo a b) :
      J.L (K.curve u) = J.L A ∧ J.Y (K.curve u) = J.Y A := by
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (line u m)
    rw [h,← sub_eq_zero,← map_sub,← hs,map_smul,ln,smul_zero]
    simp [← sub_eq_zero,← map_sub,← hs,yn]
  have yt : J.Y (K.curve t) = J.Y A := by rw [h,← sub_eq_zero,← map_sub,yv]
  have good (u) (m : u ∈ Ioo a b) : J.L (ray K u t) = 1 := by
    rw [ray,map_sub,(on u m).1,← map_sub,one]
  refine ⟨J,Icc c d,inc.trans sub,⟨f,isCompact_Icc,inc.trans (sub.trans w.sub),?_,
    ⟨c,⟨le_rfl,cd.le⟩,by rw [good c ct]; exact one_pos⟩,?_⟩,?_,c,d,cd,rfl⟩
  · intro p pc
    filter_upwards [isOpen_Ioo.mem_nhds (inc pc)] with u hu
    simp [signal,ray,(on u hu).2,yt]
  · intro m
    apply interval_off cd (value (J.X ∘ K.curve) (J.L ∘ K.curve) m)
    intro u hu v hv eq
    obtain ⟨lu,yu⟩ := on u (inc hu)
    obtain ⟨lv,yv'⟩ := on v (inc hv)
    simp only [value,Function.comp_apply,lu,lv,sub_left_inj] at eq
    apply View.self_inj K t (w.sub (sub (inc hu))) (w.sub (sub (inc hv)))
    exact sub_eq_zero.mp (f _ (by rw [map_sub,lu,lv,sub_self]) (by rw [map_sub,eq,sub_self])
      (by rw [map_sub,yu,yv',sub_self]))
  intro p pc
  filter_upwards [isOpen_Ioo.mem_nhds (inc pc)] with u hu
  rw [ray,map_sub,(on u hu).1,(on p (inc pc)).1,sub_self]

end
end Tame.Level

end
