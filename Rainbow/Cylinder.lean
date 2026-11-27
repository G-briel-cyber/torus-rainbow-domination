import Rainbow.Base

namespace Rainbow
def phase (m : Nat) (i j : Int) := (2*i+j) % (2*(m:Int))
def stepLen (m : Nat) := t m + t m % 2
def height (m : Nat) (a j : Int) := a+t m*((j-a)/stepLen m)
def paint (h : Int) : Lamp := if h%2=0 then .red else .blue
def strip (m : Nat) : Grid := fun i j =>
  if phase m i j % 3 = 0 then paint (height m (phase m i j / 3) j) else .off

theorem strip_rows (m : Nat) (i j : Int) : strip m (i+m) j = strip m i j := by
  have h : phase m (i+m) j = phase m i j := by
    unfold phase; rw [show 2*(i+(m:Int))+j=(2*i+j)+2*m by omega, Int.add_emod_self]
  simp only [strip, h]
theorem paint_wt (h : Int) : (paint h).wt = 1 := by unfold paint; split <;> rfl
theorem paint_on (h : Int) : paint h ≠ .off := by unfold paint; split <;> decide
private theorem paint_neighbours (x : Int) (c : Bool) :
    (paint x).bit c = true ∨ (paint (x+1)).bit c = true := by
  unfold paint; split <;> split <;> cases c <;> simp_all [Lamp.bit] <;> omega
theorem strip_wt (m : Nat) (i j : Int) : (strip m i j).wt = if phase m i j % 3 = 0 then 1 else 0 := by
  unfold strip; split
  · exact paint_wt _
  · rfl
private theorem height_step (m : Nat) (a j : Int) : height m (a+1) (j+1) = height m a j + 1 := by
  unfold height; rw [show j+1-(a+1) = j-a by omega]; omega
private theorem height_wrap {m : Nat} (hm : 3 ≤ m) (a j h : Int)
    (ha : a+1=t m) (hh : a+h=stepLen m) : height m 0 (j+h) = height m a j + 1 := by
  have hH : stepLen m ≠ 0 := by unfold stepLen t; omega
  unfold height
  rw [show j+h-0 = (j-a)+1*stepLen m by omega, Int.add_mul_ediv_right _ 1 hH, Int.mul_add, Int.mul_one]
  omega

-- Recover a neighbouring phase, either before or just after the modular seam.
private theorem phase_move {m : Nat} {i j u v k b : Int}
    (hc : 2*u+v=(2*i+j)+k) (hb : 0 ≤ b) (ht : b < 2*(m:Int))
    (hs : phase m i j+k=b ∨ phase m i j+k=b+2*(m:Int)) : phase m u v = b := by
  unfold phase at *; rw [hc, ← Int.emod_add_emod (2*i+j) (2*(m:Int)) k]
  rcases hs with hs|hs
  · rw [hs]; exact Int.emod_eq_of_lt hb ht
  · rw [hs, Int.add_emod_self]; exact Int.emod_eq_of_lt hb ht
private theorem at_lamp {m : Nat} {i j a : Int} (hp : phase m i j = 3*a) :
    strip m i j = paint (height m a j) := by
  unfold strip; rw [hp, if_pos (by omega), show 3*a/3=a by omega]

private theorem regular_next {m : Nat} {i j a : Int} (ha : 0 ≤ a)
    (hp : phase m i j=3*a) (hn : 3*(a+1)<2*(m:Int)) (c : Bool) :
    (strip m i j).bit c = true ∨ (strip m (i+1) (j+1)).bit c = true := by
  have pp : phase m (i+1) (j+1) = 3*(a+1) :=
    phase_move (k:=3) (i:=i) (j:=j) (by omega) (by omega) hn (Or.inl (by omega))
  rw [at_lamp hp, at_lamp pp, height_step]; apply paint_neighbours
private theorem wrap_next {m : Nat} (hm : 3 ≤ m) {i j a u h : Int}
    (hp : phase m i j=3*a) (ha : a+1=t m) (hh : a+h=stepLen m)
    (hc : 2*u+(j+h)=(2*i+j)+(2*(m:Int)-3*a)) (c : Bool) :
    (strip m i j).bit c = true ∨ (strip m u (j+h)).bit c = true := by
  have pp : phase m u (j+h) = 3*0 := phase_move (i:=i) (j:=j) hc (by omega) (by omega) (Or.inr (by omega))
  rw [at_lamp hp, at_lamp pp, height_wrap hm a j h ha hh]; apply paint_neighbours

/-- The explicitly coloured infinite cylinder satisfies the four-neighbour rule. -/
theorem strip_valid (m : Nat) (hm : 3 ≤ m) (i j : Int) : localOK (strip m) i j := by
  let s := phase m i j
  let a := s/3
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega : 2*(m:Int) ≠ 0)
  have hsM : s < 2*(m:Int) := Int.emod_lt_of_pos _ (by omega)
  have hs : phase m i j = s := rfl
  have ha : 0 ≤ a := by dsimp [a]; omega
  change OK _ _ _ _ _
  by_cases eq0 : s=3*a
  · left; rw [at_lamp (hs.trans eq0)]; apply paint_on
  right; intro c
  by_cases rem1 : s=3*a+1
  · have hL : phase m i (j-1) = 3*a := phase_move (i:=i) (j:=j) (k:=-1)
        (by omega) (by omega) (by omega) (Or.inl (by omega))
    by_cases hgap : 3*(a+1)<2*(m:Int)
    · have h := regular_next ha hL hgap c
      rw [show j-1+1=j by omega] at h; rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    · by_cases full : 3*(a+1)=2*(m:Int)
      · have h := wrap_next hm (i:=i) (j:=j-1) (u:=i+1) (h:=1) hL
            (by dsimp [t]; omega) (by dsimp [stepLen,t]; omega) (by omega) c
        rw [show j-1+1=j by omega] at h; rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · have h := wrap_next hm (i:=i) (j:=j-1) (u:=i) (h:=2) hL
            (by dsimp [t]; omega) (by dsimp [stepLen,t]; omega) (by omega) c
        rw [show j-1+2=j+1 by omega] at h; rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  · have rem2 : s=3*a+2 := by omega
    have hU : phase m (i-1) j = 3*a := phase_move (i:=i) (j:=j) (k:=-2)
        (by omega) (by omega) (by omega) (Or.inl (by omega))
    by_cases hgap : 3*(a+1)<2*(m:Int)
    · have h := regular_next ha hU hgap c
      rw [show i-1+1=i by omega] at h; rcases h with h|h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    · have h := wrap_next hm (i:=i-1) (j:=j) (u:=i) (h:=1) hU
            (by dsimp [t]; omega) (by dsimp [stepLen,t]; omega) (by omega) c
      rcases h with h|h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
end Rainbow
