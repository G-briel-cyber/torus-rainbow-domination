import Lean

/-! A torus labelling is represented by its doubly-periodic lift to the integer
grid. The cost counts each colour in exactly one fundamental rectangle. -/
namespace Rainbow

inductive Lamp where | off | red | blue | both
  deriving DecidableEq, Repr

namespace Lamp
def bit : Lamp → Bool → Bool
  | .off, _ => false | .both, _ => true | .red, c => c | .blue, c => !c
def wt : Lamp → Int
  | .off => 0 | .red => 1 | .blue => 1 | .both => 2
def join : Lamp → Lamp → Lamp
  | .off, y => y | x, .off => x | .red, .red => .red | .blue, .blue => .blue | _, _ => .both
def sub (x y : Lamp) : Prop := ∀ c, x.bit c = true → y.bit c = true
theorem sub_refl (x : Lamp) : sub x x := fun _ h => h
theorem join_left (x y : Lamp) : sub x (join x y) := by
  intro c; cases x <;> cases y <;> cases c <;> decide
theorem join_right (x y : Lamp) : sub y (join x y) := by
  intro c; cases x <;> cases y <;> cases c <;> decide
theorem wt_join (x y : Lamp) : (join x y).wt ≤ x.wt + y.wt := by cases x <;> cases y <;> decide
theorem wt_nonneg (x : Lamp) : 0 ≤ x.wt := by cases x <;> decide
theorem nonempty_of_sub {x y : Lamp} (h : sub x y) (hx : x ≠ .off) : y ≠ .off := by
  intro he; subst y
  cases x with
  | off => exact hx rfl
  | red => exact (by decide : false ≠ true) (h true rfl)
  | blue => exact (by decide : false ≠ true) (h false rfl)
  | both => exact (by decide : false ≠ true) (h true rfl)
end Lamp

def OK (z l r u d : Lamp) : Prop := z ≠ .off ∨ ∀ c : Bool,
  l.bit c = true ∨ r.bit c = true ∨ u.bit c = true ∨ d.bit c = true

theorem ok_mono {z l r u d Z L R U D : Lamp} (hz : z.sub Z) (hl : l.sub L)
    (hr : r.sub R) (hu : u.sub U) (hd : d.sub D) (h : OK z l r u d) : OK Z L R U D := by
  rcases h with h | h
  · exact Or.inl (Lamp.nonempty_of_sub hz h)
  · right; intro c; rcases h c with a | a | a | a
    · exact Or.inl (hl c a)
    · exact Or.inr (Or.inl (hr c a))
    · exact Or.inr (Or.inr (Or.inl (hu c a)))
    · exact Or.inr (Or.inr (Or.inr (hd c a)))

private def unit (x : Lamp) (b : Bool) : Int := if x.bit b then 1 else 0
private theorem unit_nn (x : Lamp) (b : Bool) : 0 ≤ unit x b := by unfold unit; split <;> decide
private theorem unit_sum (x : Lamp) : unit x true + unit x false = x.wt := by cases x <;> decide
private theorem one_colour {l r u d : Lamp} (c : Bool)
    (h : l.bit c = true ∨ r.bit c = true ∨ u.bit c = true ∨ d.bit c = true) :
    1 ≤ unit l c + unit r c + unit u c + unit d c := by
  have h1 := unit_nn l c; have h2 := unit_nn r c; have h3 := unit_nn u c; have h4 := unit_nn d c
  rcases h with h|h|h|h
  · have e : unit l c=1 := by simp [unit,h]; done
    omega
  · have e : unit r c=1 := by simp [unit,h]; done
    omega
  · have e : unit u c=1 := by simp [unit,h]; done
    omega
  · have e : unit d c=1 := by simp [unit,h]; done
    omega

theorem ok_inc {z l r u d : Lamp} (h : OK z l r u d) :
    2 ≤ 2*z.wt + l.wt + r.wt + u.wt + d.wt := by
  rcases h with hz | h
  · have hw : 1 ≤ z.wt := by cases z <;> simp_all [Lamp.wt]
    have h1 := l.wt_nonneg; have h2 := r.wt_nonneg; have h3 := u.wt_nonneg; have h4 := d.wt_nonneg; omega
  · have hr := one_colour true (h true); have hb := one_colour false (h false)
    have e1 := unit_sum l; have e2 := unit_sum r; have e3 := unit_sum u; have e4 := unit_sum d
    have hz := z.wt_nonneg; omega

-- Finite sum over the integer interval [a,a+k).
def span (f : Int → Int) (a : Int) : Nat → Int
  | 0 => 0 | k+1 => span f a k + f (a+k)

theorem span_congr {f g : Int → Int} (a : Int) (k : Nat)
    (h : ∀ i, a ≤ i → i < a+k → f i = g i) : span f a k = span g a k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [span]; rw [ih (by intro i hi hi'; apply h i hi; omega), h (a+k) (by omega) (by omega)]
theorem span_mono {f g : Int → Int} (a : Int) (k : Nat)
    (h : ∀ i, a ≤ i → i < a+k → f i ≤ g i) : span f a k ≤ span g a k := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih => exact Int.add_le_add (ih (by intro i hi hi'; apply h i hi; omega))
                          (h (a+k) (by omega) (by omega))
theorem span_add (f g : Int → Int) (a : Int) (k : Nat) :
    span (fun i => f i + g i) a k = span f a k + span g a k := by
  induction k with | zero => rfl | succ k ih => simp only [span, ih]; omega
theorem span_mul (b : Int) (f : Int → Int) (a : Int) (k : Nat) :
    span (fun i => b*f i) a k = b * span f a k := by
  induction k with | zero => simp [span] | succ k ih => simp [span, ih, Int.mul_add]
theorem span_const (v a : Int) (k : Nat) : span (fun _ => v) a k = (k:Int)*v := by
  induction k with
  | zero => simp [span]
  | succ k ih => simp [span, ih, Int.add_mul]
theorem span_peel (f : Int → Int) (a : Int) (k : Nat) :
    span f a (k+1) = f a + span f (a+1) k := by
  induction k with
  | zero => simp [span]
  | succ k ih => change span f a (k+1) + _ = _ + (span f (a+1) k + _)
                 rw [ih, show a + ((k+1:Nat):Int) = a+1+k by omega]; omega
theorem span_shift (f : Int → Int) (a b : Int) (k : Nat) :
    span (fun i => f (i+b)) a k = span f (a+b) k := by
  induction k with | zero => rfl | succ k ih => simp only [span, ih]; rw [show a + k + b = a + b + k by omega]
theorem span_rotate (f : Int → Int) (k : Nat) (p : ∀ i, f (i+k) = f i) (a : Int) :
    span f (a+1) k = span f a k := by
  have h := span_peel f a k; simp only [span, p] at h; omega
theorem span_right (f : Int → Int) (k : Nat) (p : ∀ i, f (i+k) = f i) :
    span (fun i => f (i+1)) 0 k = span f 0 k := by rw [span_shift]; exact span_rotate f k p 0
theorem span_left (f : Int → Int) (k : Nat) (p : ∀ i, f (i+k) = f i) :
    span (fun i => f (i-1)) 0 k = span f 0 k := by
  change span (fun i => f (i+(-1))) 0 k = _
  rw [span_shift]; exact (span_rotate f k p (-1)).symm

abbrev Grid := Int → Int → Lamp
def localOK (f : Grid) (i j : Int) := OK (f i j) (f i (j-1)) (f i (j+1)) (f (i-1) j) (f (i+1) j)
structure Valid (m n : Nat) (f : Grid) : Prop where
  rows : ∀ i j : Int, f (i+m) j = f i j
  cols : ∀ i j : Int, f i (j+n) = f i j
  served : ∀ i j : Int, localOK f i j
def colWt (m : Nat) (f : Grid) (j : Int) := span (fun i => (f i j).wt) 0 m
def weight (m n : Nat) (f : Grid) := span (colWt m f) 0 n
def t (m : Nat) : Int := (2*(m:Int)+2)/3

theorem weight_nonneg (m n : Nat) (f : Grid) : 0 ≤ weight m n f := by
  have h j : 0 ≤ colWt m f j := by
    have z := span_mono (f := fun _ => 0) (g := fun i => (f i j).wt) 0 m (fun i _ _ => (f i j).wt_nonneg)
    simpa [span_const, colWt] using z
  have z := span_mono (f := fun _ => 0) (g := colWt m f) 0 n (fun j _ _ => h j)
  simpa [span_const, weight] using z
end Rainbow
