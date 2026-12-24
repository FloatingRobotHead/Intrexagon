module
public import BlendInj

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Filter
noncomputable section

namespace BlendLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Follows (δ : ℝ) (C A B : E → R3) (a b : E) (k : E × ℝ × ℝ → R3) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (-1:ℝ) 1, ∀ v ∈ Icc (-1:ℝ) 1,
    k ((1-t) • a + t • b,u,v) =
      joinMap δ (C a) (C b) (A a) (A b) (B a) (B b) t u v

def box := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

theorem piece (C A B : E → R3) (a b : E)
    (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (C b - C a) ((1-s) • A a + s • A b) ((1-t) • B a + t • B b) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, Follows δ C A B a b k →
      InjOn k (segment ℝ a b ×ˢ box) ∧
        ∀ p ∈ segment ℝ a b ×ˢ box, ∀ x, x = a ∨ x = b → p.1 ≠ x →
          ∃ y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧
            0 < vol (k p - C x) (A x) (B x) * vol (C y - C x) (A x) (B x) := by
  filter_upwards [joinMap_regular _ _ _ _ _ _ nz] with δ reg k l
  have param (p : E × ℝ × ℝ) (hp : p ∈ segment ℝ a b ×ˢ box) :
      ∃ t ∈ Icc (0:ℝ) 1, p.1 = (1-t) • a + t • b ∧
        k p = joinMap δ (C a) (C b) (A a) (A b) (B a) (B b) t p.2.1 p.2.2 := by
    have m := hp.1
    rw [segment_eq_image] at m
    obtain ⟨t,ht,e⟩ := m
    exact ⟨t,ht,e.symm,(congrArg (fun x => k (x,p.2)) e.symm).trans
      (l t ht _ hp.2.1 _ hp.2.2)⟩
  constructor
  · intro x hx y hy eq
    obtain ⟨t,_,ex,dx⟩ := param x hx
    obtain ⟨r,_,ey,dy⟩ := param y hy
    obtain ⟨rfl,u,v⟩ := reg.1 _ _ _ _ _ _ (dx.symm.trans (eq.trans dy))
    exact Prod.ext (ex.trans ey.symm) (Prod.ext u v)
  intro p hp x e ne
  obtain ⟨t,ht,ep,d⟩ := param p hp
  have test := reg.2 t _ hp.2.1 _ hp.2.2
  rw [d]
  rcases e with rfl|rfl
  · exact ⟨b,.inl ⟨rfl,rfl⟩,test.1 (ht.1.lt_of_ne fun e => ne (by simpa [← e] using ep))⟩
  exact ⟨a,.inr ⟨rfl,rfl⟩,test.2 (ht.2.lt_of_ne fun e => ne (by simpa [e] using ep))⟩

theorem exclusive {u v w : ℝ} (a : 0 < w*u) (b : 0 < w*v) (c : u*v < 0) : False := by
  have e := mul_pos a b
  rw [mul_mul_mul_comm] at e
  exact e.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg w) c.le)

end BlendLocal
open BlendLocal

theorem blend_local {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {Z : Set E} (a b : J → E) (cover : Z = ⋃ i, segment ℝ (a i) (b i))
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i)
    (C A B : E → R3)
    (nz : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (C (b i) - C (a i)) ((1-s) • A (a i) + s • A (b i))
        ((1-t) • B (a i) + t • B (b i)) ≠ 0)
    (adj : ∀ i j, i ≠ j → ∀ x y z,
      (x = a i ∧ y = b i ∨ x = b i ∧ y = a i) →
      (x = a j ∧ z = b j ∨ x = b j ∧ z = a j) →
      vol (C y - C x) (A x) (B x) * vol (C z - C x) (A x) (B x) < 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k : E × ℝ × ℝ → R3,
      (∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ u ∈ Icc (-1:ℝ) 1, ∀ v ∈ Icc (-1:ℝ) 1,
        k ((1-t) • a i + t • b i,u,v) =
          joinMap δ (C (a i)) (C (b i)) (A (a i)) (A (b i)) (B (a i)) (B (b i)) t u v) →
      ∀ x ∈ Z, ∃ O ∈ 𝓝 (x,(0:ℝ),(0:ℝ)), InjOn k (O ∩ (Prod.fst ⁻¹' Z)) := by
  filter_upwards [eventually_all.mpr (fun i => piece C A B (a i) (b i) (nz i))] with δ reg k hk x _
  let S := {y | ∀ i, y ∈ segment ℝ (a i) (b i) → x ∈ segment ℝ (a i) (b i)}
  have m : S ∈ 𝓝 x := by
    apply eventually_all.mpr
    intro i
    by_cases e : x ∈ segment ℝ (a i) (b i)
    · exact Eventually.of_forall (fun _ _ => e)
    have closed : IsClosed (segment ℝ (a i) (b i)) := by
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    have off : ∀ᶠ y in 𝓝 x, y ∉ segment ℝ (a i) (b i) := closed.isOpen_compl.mem_nhds e
    exact off.mono fun _ ey f => (ey f).elim
  have h : Icc (-1:ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) zero_lt_one
  refine ⟨S ×ˢ box,prod_mem_nhds m (prod_mem_nhds h h),?_⟩
  rintro p ⟨⟨sp,bp⟩,hp⟩ q ⟨⟨sq,bq⟩,hq⟩ eq
  rw [mem_preimage,cover] at hp hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  by_cases e : i = j
  · subst j
    exact (reg i k (hk i)).1 ⟨hi,bp⟩ ⟨hj,bq⟩ eq
  have xi := sp i hi
  have xj := sq j hj
  by_cases pp : p.1 = x
  · exact (reg j k (hk j)).1 ⟨pp.symm ▸ xj,bp⟩ ⟨hj,bq⟩ eq
  by_cases qq : q.1 = x
  · exact (reg i k (hk i)).1 ⟨hi,bp⟩ ⟨qq.symm ▸ xi,bq⟩ eq
  obtain ⟨y,ey,l⟩ := (reg i k (hk i)).2 p ⟨hi,bp⟩ x (meet i j e x xi xj) pp
  obtain ⟨z,ez,r⟩ := (reg j k (hk j)).2 q ⟨hj,bq⟩ x (meet j i (Ne.symm e) x xj xi) qq
  rw [eq] at l
  exact (exclusive l r (adj i j e x y z ey ez)).elim

end
end WeakSakuma.Position
end
