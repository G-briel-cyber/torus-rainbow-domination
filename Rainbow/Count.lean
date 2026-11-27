import Rainbow.Cylinder

namespace Rainbow
private theorem count_base (b : Int) (hb : b=0 ∨ b=1) (k : Nat) :
    span (fun i => if (2*i+b)%3=0 then (1:Int) else 0) 0 k = ((k:Int)+2-b)/3 := by
  induction k with
  | zero => simp only [span]; omega
  | succ k ih => simp only [span, ih, Int.zero_add]; split <;> omega

theorem col_base (m : Nat) (b : Int) (hb : b=0 ∨ b=1) : colWt m (strip m) b = ((m:Int)+2-b)/3 := by
  unfold colWt; rw [← count_base b hb m]
  apply span_congr; intro i hi ht; rw [strip_wt]; unfold phase
  have hh : (2*i+b)%(2*(m:Int))=2*i+b := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hh]
private theorem col_step (m : Nat) (j : Int) : colWt m (strip m) (j+2) = colWt m (strip m) j := by
  let w := fun i => (strip m i j).wt
  have per : ∀ i : Int, w (i+m)=w i := fun i => congrArg Lamp.wt (strip_rows m i j)
  unfold colWt; rw [← span_right w m per]; apply span_congr; intro i _ _
  dsimp [w]; rw [strip_wt, strip_wt]; unfold phase; rw [show 2*i+(j+2)=2*(i+1)+j by omega]
private theorem col_nat (m : Nat) : ∀ k : Nat, colWt m (strip m) k = ((m:Int)+2-(k:Int)%2)/3
  | 0 => by simpa using col_base m 0 (Or.inl rfl)
  | 1 => by simpa using col_base m 1 (Or.inr rfl)
  | k+2 => by
      rw [show ((k+2:Nat):Int) = (k:Int)+2 by omega, col_step, col_nat m k]; omega

private theorem pair_at (m k : Nat) :
    colWt m (strip m) (-1+(k:Int)) + colWt m (strip m) (-1+((k+1:Nat):Int)) = t m := by
  have h := col_step m (-1+(k:Int))
  rw [show -1+(k:Int)+2=((k+1:Nat):Int) by omega, col_nat] at h
  rw [← h, show -1+((k+1:Nat):Int)=(k:Int) by omega, col_nat]; unfold t
  have ha : (m:Int)%3=0 ∨ (m:Int)%3=1 ∨ (m:Int)%3=2 := by omega
  have hb : (k:Int)%2=0 ∨ (k:Int)%2=1 := by omega
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb <;> omega

/-- From column -1, the odd extra column, if any, is the cheaper one. -/
theorem strip_span (m : Nat) : ∀ k : Nat,
    span (colWt m (strip m)) (-1) k = ((k:Int)*t m)/2
  | 0 => by simp [span]
  | 1 => by
      have h := col_step m (-1); rw [show (-1:Int)+2=1 by decide, col_base m 1 (Or.inr rfl)] at h
      simp [span]; unfold t
      have ha : (m:Int)%3=0 ∨ (m:Int)%3=1 ∨ (m:Int)%3=2 := by omega
      rcases ha with ha|ha|ha <;> omega
  | k+2 => by
      change (span (colWt m (strip m)) (-1) k + _) + _ = _
      rw [strip_span m k, Int.add_assoc, pair_at m k]
      rw [show ((k+2:Nat):Int)=(k:Int)+2 by omega, Int.add_mul]; omega
end Rainbow
