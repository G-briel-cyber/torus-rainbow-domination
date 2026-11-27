import Rainbow.Lower
import Rainbow.Seam
import Rainbow.Period

namespace Rainbow
private theorem leastNat (P : Nat → Prop) (k : Nat) : P k → ∃ l, P l ∧ ∀ b, P b → l≤b := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h : ∃ j, j<k ∧ P j
    · obtain ⟨j,hj,hp⟩ := h; exact ih j hj hp
    · refine ⟨k,hk,?_⟩; intro b hb; by_cases lt : b<k
      · exact False.elim (h ⟨b,lt,hb⟩)
      · omega

def Attains (m n k : Nat) : Prop := ∃ f : Grid, Valid m n f ∧ weight m n f = (k:Int)
private theorem hasMin (m n : Nat) : ∃ k, Attains m n k ∧ ∀ b, Attains m n b → k≤b := by
  let f : Grid := fun _ _ => .red
  have v : Valid m n f := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => Or.inl (by decide : Lamp.red ≠ .off)⟩
  have w := weight_nonneg m n f
  apply leastNat _ (weight m n f).toNat
  exact ⟨f,v,(Int.toNat_of_nonneg w).symm⟩

/-- The true optimum: the least weight among ALL valid torus labellings. -/
noncomputable def gamma (m n : Nat) : Nat := Classical.choose (hasMin m n)
theorem gamma_spec (m n : Nat) : Attains m n (gamma m n) ∧ ∀ b, Attains m n b → gamma m n ≤ b :=
  Classical.choose_spec (hasMin m n)
theorem gamma_le_of_valid {m n : Nat} {f : Grid} (h : Valid m n f) : (gamma m n : Int) ≤ weight m n f := by
  have hw := weight_nonneg m n f
  have e := Int.toNat_of_nonneg hw
  have hh := (gamma_spec m n).2 (weight m n f).toNat ⟨f,h,e.symm⟩; omega

/-- Both integer-rounded bounds, with no graph-theoretic hypotheses besides size. -/
theorem torus_bounds (m n : Nat) (hm : 3≤m) (hn : 3≤n) :
    ((n:Int)*t m+1)/2 ≤ (gamma m n : Int) ∧
    (gamma m n : Int) ≤ (((n:Int)+2)*t m)/2 := by
  obtain ⟨f,hf,hw⟩ := (gamma_spec m n).1
  have lo := lower hf; rw [hw] at lo
  obtain ⟨hv,hu⟩ := upper m n hm hn
  have hh := gamma_le_of_valid hv
  exact ⟨by omega,by omega⟩

/-- Twice the difference from the UNROUNDED linear lower bound, so that no
real arithmetic or ambiguous rounding of the additive constant is involved. -/
theorem bounded_gap (m n : Nat) (hm : 3≤m) (hn : 3≤n) :
    0 ≤ 2*(gamma m n : Int)-(n:Int)*t m ∧
    2*(gamma m n : Int)-(n:Int)*t m ≤ 2*t m := by
  obtain ⟨hl,hu⟩ := torus_bounds m n hm hn; rw [Int.add_mul] at hu; omega

theorem exact_when_fits (m n : Nat) (hm : 3≤m) (hn : 3≤n) (fit : Fits m n) :
    2*(gamma m n : Int) = (n:Int)*t m := by
  have lo := (torus_bounds m n hm hn).1
  have hi := gamma_le_of_valid (period_valid m n hm fit)
  rw [period_weight m n hm fit] at hi; omega

theorem exact_seven_series (k : Nat) (hk : 1≤k) : gamma 7 (84*k)=210*k := by
  have t7 : t 7 = 5 := by decide
  have H7 : stepLen 7 = 6 := by decide
  have fit : Fits 7 (84*k) := by
    constructor
    · refine ⟨6*(k:Int),?_⟩; simp; omega
    · right; rw [H7]; refine ⟨7*(k:Int),?_⟩; simp; omega
  have h := exact_when_fits 7 (84*k) (by decide) (by omega) fit
  rw [t7] at h; omega

theorem exact_seven_eightyfour : gamma 7 84 = 210 := by simpa using exact_seven_series 1 (by decide)

end Rainbow
