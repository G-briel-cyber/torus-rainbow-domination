import Rainbow.Count

namespace Rainbow
/-- Sufficient horizontal period: a multiple of 2m, and, when t is odd,
also a multiple of twice the total horizontal step length. -/
def Fits (m n : Nat) : Prop := (2*(m:Int) ∣ (n:Int)) ∧
    (t m%2=0 ∨ 2*stepLen m ∣ (n:Int))

private theorem paint_even_shift (u k : Int) : paint (u+k*2)=paint u := by
  simp [paint,Int.add_mul_emod_self]

private theorem shade_period (m : Nat) (hm : 3≤m) (n : Nat) (h : t m%2=0 ∨ 2*stepLen m ∣ (n:Int)) (a j : Int) :
    paint (height m a (j+n))=paint (height m a j) := by
  rcases h with even | div
  · have simpl (v : Int) : paint (height m a v)=paint a := by
      unfold height; have he := Int.ediv_mul_cancel_of_emod_eq_zero even
      let b := (v-a)/stepLen m
      change paint (a+t m*b)=_
      have hprod : t m*b=((t m/2)*b)*2 := by
        calc t m*b = ((t m/2)*2)*b := congrArg (fun z => z*b) he.symm
             _ = _ := by simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      rw [hprod,paint_even_shift]
    rw [simpl,simpl]
  · obtain ⟨k,hk⟩ := div
    have hprod : (n:Int)=(k*2)*stepLen m := by rw [hk]; simp [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    have hH : stepLen m ≠ 0 := by unfold stepLen t; omega
    unfold height
    rw [show j+(n:Int)-a=(j-a)+(k*2)*stepLen m by omega,Int.add_mul_ediv_right _ _ hH,Int.mul_add]
    rw [← Int.mul_assoc, ← Int.add_assoc, paint_even_shift]

theorem period_valid (m n : Nat) (hm : 3≤m) (h : Fits m n) : Valid m n (strip m) := by
  refine ⟨strip_rows m, ?_, strip_valid m hm⟩
  intro i j
  obtain ⟨k,hk⟩ := h.1
  have hp : phase m i (j+n) = phase m i j := by
    unfold phase; rw [show 2*i+(j+(n:Int))=(2*i+j)+(2*(m:Int))*k by omega, Int.add_mul_emod_self_left]
  simp only [strip,hp]; split
  · apply shade_period m hm n h.2
  · rfl

theorem period_weight (m n : Nat) (hm : 3≤m) (h : Fits m n) :
    weight m n (strip m) = ((n:Int)*t m)/2 := by
  have v := period_valid m n hm h
  have per (j : Int) : colWt m (strip m) (j+n) = colWt m (strip m) j := by
    apply span_congr; intro i _ _; rw [v.cols]
  exact (span_rotate _ n per (-1)).trans (strip_span m n)
end Rainbow
