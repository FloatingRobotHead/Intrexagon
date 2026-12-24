module

public import Tame.Embedded

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift
open Model
noncomputable section

namespace Chamber

def blend (t : Time) (f g : Fin 6 → ℝ × ℝ) (i : Fin 6) :=
  (mix t (f i).1 (g i).1, mix t (f i).2 (g i).2)

abbrev Data := ℝ × Point

def total (u : Data) := -u.1 + u.2.1 + u.2.2.1 - u.2.2.2

def decode (u : Data) : Point :=
  ((u.2.1 + u.2.2.1) / total u, u.2.1 / total u, (u.1-u.2.2.2) / total u)

def cols (u z : Data) : Fin 6 → ℝ × ℝ :=
  ![(total u,0),(u.1,z.1),(u.2.1,z.2.1),(u.2.2.1,z.2.2.1),(u.2.2.2,z.2.2.2),(0,total z)]

theorem decode_row (q : Data) (ne : total q ≠ 0) :
    q.1 = ((decode q).1 - 1 + (decode q).2.2) / (2*(1/total q)) ∧
    q.2.1 = (decode q).2.1 / (1/total q) ∧
    q.2.2.1 = ((decode q).1 - (decode q).2.1) / (1/total q) ∧
    q.2.2.2 = ((decode q).1 - 1 - (decode q).2.2) / (2*(1/total q)) := by
  simp only [decode]
  repeat' apply And.intro
  all_goals field_simp
  all_goals (try unfold total); ring

theorem cols_decode {u z : Data} (hu : total u ≠ 0) (hz : total z ≠ 0) :
    cols u z = changed 0 (1/total u) (1/total z) (decode u) (decode z) := by
  obtain ⟨a,b,c,d⟩ := decode_row u hu
  obtain ⟨e,f,g,h⟩ := decode_row z hz
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  refine ⟨Prod.ext (one_div_one_div _).symm rfl, Prod.ext a e, ?_, ?_, Prod.ext d h,
    Prod.ext rfl (one_div_one_div _).symm⟩
  · change _ = changed 0 _ _ _ _ 2
    rw [changed,zero_mul,zero_mul,zero_add,zero_add]
    exact Prod.ext b f
  · change _ = changed 0 _ _ _ _ 3
    rw [changed,sub_zero,one_mul,one_mul]
    exact Prod.ext c g

def path (t : Time) (u z : Data) : Data :=
  (mix t u.1 z.1, mix t u.2.1 z.2.1, mix t u.2.2.1 z.2.2.1, mix t u.2.2.2 z.2.2.2)

theorem total_path (t : Time) (u z : Data) :
    total (path t u z) = mix t (total u) (total z) := by
  simp only [total,path,mix,mul_add,mul_sub,mul_neg]
  abel

theorem cols_path (t : Time) (u z u' z' : Data) :
    cols (path t u u') (path t z z') = blend t (cols u z) (cols u' z') := by
  have zero : mix t 0 0 = 0 := by simp [mix]
  apply funext
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨Prod.ext (total_path t u u') zero.symm, rfl, rfl, rfl, rfl,
    Prod.ext zero.symm (total_path t z z')⟩

def hex (u z : Data) (i : Fin 6) :=
  modelSpaceVertex 0 (decode u) (decode z) (cyclicIndex i)

theorem cont_space : Continuous toSpace := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨continuous_fst, continuous_snd.fst, continuous_snd.snd⟩

theorem cont_hex {u z : Time → Data}
    (cu : Continuous u) (cz : Continuous z)
    (hu : ∀ t, total (u t) ≠ 0) (hz : ∀ t, total (z t) ≠ 0) :
    Continuous (fun t => hex (u t) (z t)) := by
  have moving {x : Time → Data} (cx : Continuous x) (nx : ∀ t, total (x t) ≠ 0) :
      Continuous fun t => toSpace (decode (x t)) := by
    apply cont_space.comp
    unfold decode total
    fun_prop (disch := exact nx)
  have vertices : ∀ j, Continuous fun t => modelSpaceVertex 0 (decode (u t)) (decode (z t)) j := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    have fixed (i) : Continuous fun _ : Time => modelSpaceVertex 0 0 0 i := continuous_const
    exact ⟨moving cu hu, fixed 1, fixed 2, fixed 3, fixed 4, moving cz hz⟩
  exact continuous_pi fun i => vertices (cyclicIndex i)

theorem transfer {u z u' z' : Data}
    (hu : 0 < total u) (hz : 0 < total z) (hu' : 0 < total u') (hz' : 0 < total z')
    (h : ∀ t : Time, Ordered (blend t (cols u z) (cols u' z')))
    : TrefoilHexagon (hex u' z') ↔ TrefoilHexagon (hex u z) := by
  let F := fun t => hex (path t u u') (path t z z')
  have ru (t) : total (path t u u') ≠ 0 := by rw [total_path]; exact (mix_pos t hu hu').ne'
  have rz (t) : total (path t z z') ≠ 0 := by rw [total_path]; exact (mix_pos t hz hz').ne'
  have cf : Continuous F := by
    apply cont_hex _ _ ru rz <;> simp only [path, mix] <;> fun_prop
  have ef (t) : Function.Injective (polygonMap (F t)) := by
    have sec := h t
    rw [← cols_path, cols_decode (ru t) (rz t)] at sec
    exact ordered_embedded (one_div_ne_zero (ru t)) (one_div_ne_zero (rz t)) sec
  have e0 : F 0 = hex u z := by simp [F,path,mix]
  have e1 : F 1 = hex u' z' := by simp [F,path,mix]
  have iso := embedded_hexagon_path F cf ef
  rw [e0,e1] at iso
  exact ⟨fun ⟨_,m,h⟩ => ⟨e0 ▸ ef 0,m,iso.trans h⟩,
    fun ⟨_,m,h⟩ => ⟨e1 ▸ ef 1,m,iso.symm.trans h⟩⟩

end Chamber
end
end Tame.Lift

end
