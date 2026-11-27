import Rainbow.Base

namespace Rainbow
private theorem column_inc {m n : Nat} {f : Grid} (hf : Valid m n f) (j : Int) :
    2*(m:Int) ≤ 4*colWt m f j + colWt m f (j-1) + colWt m f (j+1) := by
  let w := fun (i : Int) => (f i j).wt
  have per : ∀ i : Int, w (i+m)=w i := fun i => congrArg Lamp.wt (hf.rows i j)
  have h := span_mono (f := fun _ => (2:Int))
    (g := fun i => 2*w i + (f i (j-1)).wt + (f i (j+1)).wt + w (i-1) + w (i+1))
    0 m (fun i _ _ => ok_inc (hf.served i j))
  simp only [span_add, span_mul, span_const, span_left w m per, span_right w m per] at h
  change 2*(m:Int) ≤ 4*span w 0 m + _ + _
  unfold colWt; omega

private def pos (x : Int) := if x ≥ 0 then x else 0
private theorem pos_ge (x : Int) : x ≤ pos x := by unfold pos; split <;> omega
private theorem pos_z (x : Int) : 0 ≤ pos x := by unfold pos; split <;> omega

/-- Every valid configuration costs at least the published column lower bound. -/
theorem lower {m n : Nat} {f : Grid} (hf : Valid m n f) : (n:Int)*t m ≤ 2*weight m n f := by
  let w := colWt m f
  let d := fun j => 2*w j - t m
  let p := fun j => pos (d j)
  have wp (j : Int) : w (j+n)=w j := by
    apply span_congr; intro i _ _; exact congrArg Lamp.wt (hf.cols i j)
  have pp (j : Int) : p (j+n)=p j := by dsimp [p,d]; rw [wp]
  have loc (j : Int) : 2*p j ≤ 2*d j + p (j-1)+p (j+1) := by
    have h : 2*(m:Int) ≤ 4*w j + w (j-1) + w (j+1) := column_inc hf j
    have ha := pos_ge (d (j-1)); have hb := pos_ge (d (j+1))
    have hza := pos_z (d (j-1)); have hzb := pos_z (d (j+1))
    change 2*pos (d j) ≤ 2*d j + pos (d (j-1)) + pos (d (j+1))
    by_cases hd : 0 ≤ d j
    · rw [show pos (d j) = d j by simp [pos,hd]]; omega
    · rw [show pos (d j) = 0 by simp [pos,hd]]
      dsimp only [d,t] at hd ha hb ⊢
      omega
  have hs := span_mono (a := (0:Int)) (k := n) (h := fun j _ _ => loc j)
  simp only [span_add, span_mul, span_left p n pp, span_right p n pp] at hs
  have hsum : span d 0 n = 2*span w 0 n - (n:Int)*t m := by
    change span (fun j => 2*w j + -(t m)) 0 n = _
    rw [span_add, span_mul, span_const, Int.mul_neg]; omega
  rw [hsum] at hs; exact (by change (n:Int)*t m ≤ 2*span w 0 n; omega)
end Rainbow
