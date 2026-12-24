module

public import Intrexagon.Minor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Minor
open Matrix Module Set
noncomputable section

def rows (u z w a e f h l : ℝ) : Rows :=
  ![![1,0,0,0],![0,1,0,0],![-a,-u,w,z],![0,0,1,0],![0,0,0,1],![-l,-e,h,f]]

def Expresses (R : Rows) (u z w a e f h l : ℝ) : Prop :=
  R 2 = (-u) • R 1 + z • R 4 + w • R 3 - a • R 0 ∧
  R 5 = (-e) • R 1 + f • R 4 + h • R 3 - l • R 0

private theorem frame_row (R : Rows) (a b c d : ℝ) :
    (![a,b,c,d] ᵥ* frame R 0 1 3 4) = a • R 0 + b • R 1 + c • R 3 + d • R 4 := by
  rw [vecMul_eq_sum,Fin.sum_univ_four]
  rfl

private theorem signed_row (R : Rows) (u z w a : ℝ) :
    (![-a,-u,w,z] ᵥ* frame R 0 1 3 4) = (-u) • R 1 + z • R 4 + w • R 3 - a • R 0 := by
  rw [frame_row,neg_smul,sub_eq_neg_add,add_assoc,add_assoc,add_comm (w • R 3),add_assoc]

theorem exists_expresses {R : Rows} (ne : m R 0 1 3 4 ≠ 0) :
    ∃ u z w a e f h l, Expresses R u z w a e f h l := by
  let S : Rows := ![R 0,R 0,R 0,R 1,R 3,R 4]
  have write (X : Row) :
      ∃ u z w a : ℝ, X = (-u) • R 1 + z • R 4 + w • R 3 - a • R 0 := by
    obtain ⟨a,b,c,d,p⟩ := coords (R := S) ne X
    refine ⟨-b,d,c,-a,?_⟩
    rw [← signed_row,neg_neg,neg_neg,frame_row]
    exact p
  obtain ⟨u,z,w,a,p⟩ := write (R 2)
  obtain ⟨e,f,h,l,g⟩ := write (R 5)
  exact ⟨u,z,w,a,e,f,h,l,p,g⟩

variable {R : Rows} {u z w a e f h l : ℝ}

theorem Expresses.ratio (rel : Expresses R u z w a e f h l) (i j k d : Fin 6) :
    m R i j k d = m (rows u z w a e f h l) i j k d * m R 0 1 3 4 := by
  let S := rows u z w a e f h l
  let B := frame R 0 1 3 4
  have row : ∀ r, R r = S r ᵥ* B := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    refine ⟨?_, ?_, rel.1.trans (signed_row ..).symm, ?_, ?_, rel.2.trans (signed_row ..).symm⟩
    all_goals simp [S,B,rows,frame_row]
  have eq : frame R i j k d = frame S i j k d * B := by
    apply Matrix.ext
    intro r
    apply congrFun
    revert r
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨row i,row j,row k,row d⟩
  unfold m
  rw [eq,Matrix.det_mul]

theorem Expresses.values (rel : Expresses R u z w a e f h l) :
    let B := m R 0 1 3 4
    base R = l*B ∧ -m R 0 3 4 5 = e*B ∧ m R 0 1 3 5 = f*B ∧ -m R 0 1 4 5 = h*B ∧
    -m R 2 3 4 5 = (u*l-a*e)*B ∧ -m R 1 2 3 5 = (z*l-a*f)*B ∧
    m R 1 2 4 5 = (w*l-a*h)*B ∧ m R 1 2 3 4 = a*B ∧
    -m R 0 2 3 5 = (u*f-z*e)*B ∧ -m R 0 1 2 5 = (z*h-w*f)*B ∧
    m R 0 1 2 4 = w*B ∧ -m R 0 1 2 3 = z*B ∧ -m R 0 2 3 4 = u*B := by
  have first (B C D : Row) :
      volume (rows u z w a e f h l 0) B C D = triple (B 1) (B 2) (B 3)
        (C 1) (C 2) (C 3) (D 1) (D 2) (D 3) := by simp [volume,rows]
  have second (B C D : Row) :
      volume (rows u z w a e f h l 1) B C D = -triple (B 0) (B 2) (B 3)
        (C 0) (C 2) (C 3) (D 0) (D 2) (D 3) := by simp [volume,rows]
  let S := rows u z w a e f h l
  let B := m R 0 1 3 4

  have direct {i j k d} {c : ℝ} (eq : volume (S i) (S j) (S k) (S d) = c) :
      m R i j k d = c * B := by
    rw [rel.ratio,four (rows u z w a e f h l),← eq]
  have flipped {i j k d} {c : ℝ} (eq : -volume (S i) (S j) (S k) (S d) = c) :
      -m R i j k d = c * B := by
    rw [neg_eq_iff_eq_neg,← neg_mul]
    exact direct (neg_eq_iff_eq_neg.mp eq)
  dsimp only [base]
  repeat' apply And.intro
  all_goals first | apply direct | apply flipped
  all_goals unfold S
  all_goals try simp only [first,second]
  all_goals simp [rows,volume,triple]
  all_goals first | exact (sub_eq_neg_add ..).symm | exact (sub_eq_add_neg ..).symm

def Weights (u z w a e f h l : ℝ) : Prop :=
  0 < u ∧ 0 < z ∧ 0 < w ∧ 0 < a ∧ 0 < e ∧ 0 < f ∧ 0 < h ∧ 0 < l ∧
    0 < u*f-z*e ∧ 0 < z*h-w*f ∧ 0 < w*l-a*h

theorem complete_signs (n : base R ≠ 0)
    (pe : 0 < base R * (-m R 0 3 4 5)) (pL : 0 < base R * m R 0 1 3 4)
    (ps : 0 < base R * (-m R 2 3 4 5)) (pt : 0 < base R * (-m R 1 2 3 5))
    (pq : 0 < base R * m R 1 2 4 5) (pr : 0 < base R * m R 1 2 3 4)
    (st : 0 < base R * (-m R 0 2 3 5)) (tq : 0 < base R * (-m R 0 1 2 5)) :
    Test R ∧ ∃ u z w a e f h l, Expresses R u z w a e f h l ∧ Weights u z w a e f h l := by
  obtain ⟨u,z,w,a,e,f,h,l,rel⟩ := exists_expresses (right_ne_zero_of_mul pL.ne')
  obtain ⟨hl,he,hf,hh,hs,ht,hq,ha,hsf,hth,_⟩ := rel.values
  have pos {x y : ℝ} (eq : y = x * m R 0 1 3 4) : 0 < base R * y ↔ 0 < x := by
    rw [eq,mul_left_comm,mul_pos_iff_of_pos_right pL]
  have pl := (pos hl).mp (mul_self_pos.mpr n)
  have p := (pos he).mp pe
  have s := (pos hs).mp ps
  have t := (pos ht).mp pt
  have q := (pos hq).mp pq
  have pa := (pos ha).mp pr
  have sf := (pos hsf).mp st
  have th := (pos hth).mp tq
  have next {x y b c : ℝ} (pb : 0 < b) (px : 0 < x*l-a*b)
      (py : 0 < y*l-a*c) (lt : 0 < x*c-y*b) : 0 < c := by
    apply pos_of_mul_pos_right _ px.le
    rw [show (x*l-a*b)*c = l*(x*c-y*b)+(y*l-a*c)*b by ring]
    exact add_pos (mul_pos pl lt) (mul_pos py pb)
  have pf := next p s t sf
  have ph := next pf t q th
  have first {x b : ℝ} (pb : 0 < b) (px : 0 < x*l-a*b) : 0 < x :=
    pos_of_mul_pos_left ((mul_pos pa pb).trans (sub_pos.mp px)) pl.le
  exact ⟨⟨n,pe,(pos hf).mpr pf,(pos hh).mpr ph,pL,ps,pt,pq,pr,st,tq⟩,
    u,z,w,a,e,f,h,l,rel,first p s,first pf t,first ph q,pa,p,pf,ph,pl,sf,th,q⟩

theorem Test.relations (v : Test R) :
    ∃ u z w a e f h l, Expresses R u z w a e f h l ∧ Weights u z w a e f h l :=
  (complete_signs v.independent v.e v.L v.s v.t v.q v.r v.st v.tq).2

end
end Tame.Minor

end
