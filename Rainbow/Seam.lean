import Rainbow.Count

namespace Rainbow
def edgeCol (f : Grid) (N i j : Int) : Lamp :=
  if j=0 then (f i 0).join (f i N) else
  if j=N-1 then (f i (N-1)).join (f i (-1)) else f i j
def close (f : Grid) (n : Nat) : Grid := fun i j => edgeCol f n i (j%n)

private theorem negOneMod {N : Int} (h : 0<N) : (-1)%N = N-1 := by
  rw [← Int.add_emod_self (a:=-1) (b:=N), Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem retained (f : Grid) (n : Nat) (hn : 3 ≤ n) (i j : Int)
    (lo : -1≤j) (hi : j≤n) : (f i j).sub (close f n i j) := by
  unfold close edgeCol
  by_cases neg : j=-1
  · subst j; rw [negOneMod (by omega)]; simp only [if_neg (by omega : (n:Int)-1 ≠ 0), if_pos rfl]; apply Lamp.join_right
  by_cases last : j=n
  · subst j; rw [Int.emod_self, if_pos rfl]; apply Lamp.join_right
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  split
  · rename_i he; subst j; apply Lamp.join_left
  · split
    · rename_i he; subst j; apply Lamp.join_left
    · apply Lamp.sub_refl

theorem close_valid (m n : Nat) (hn : 3≤n) (f : Grid)
    (pr : ∀ i j : Int, f (i+m) j=f i j) (lok : ∀ i j, localOK f i j) : Valid m n (close f n) := by
  constructor
  · intro i j; simp [close,edgeCol,pr]
  · intro i j; simp [close,Int.add_emod_self]
  · intro i j
    let k := j%(n:Int)
    have lo : 0≤k := Int.emod_nonneg _ (by omega : (n:Int)≠0)
    have hi : k<n := Int.emod_lt_of_pos _ (by omega)
    have eqz (i' : Int) : close f n i' k = close f n i' j := by simp [close,k]
    have eqa (v : Int) : close f n i (k+v) = close f n i (j+v) := by simp [close,k]
    have hz := retained f n hn i k (by omega) (by omega)
    have hl := retained f n hn i (k-1) (by omega) (by omega)
    have hr := retained f n hn i (k+1) (by omega) (by omega)
    have hu := retained f n hn (i-1) k (by omega) (by omega)
    have hd := retained f n hn (i+1) k (by omega) (by omega)
    have h := ok_mono hz hl hr hu hd (lok i k)
    change OK _ _ _ _ _
    have eqm : close f n i (k-1)=close f n i (j-1) := eqa (-1)
    simpa only [eqm,eqa 1,eqz] using h

private theorem span_ends (f : Int → Int) (a : Int) (k : Nat) :
    span f a (k+2) = f a + span f (a+1) k + f (a+k+1) := by
  change span f a (k+1) + _ = _
  rw [span_peel, show a+((k+1:Nat):Int)=a+k+1 by omega]

theorem close_weight (m n : Nat) (hn : 3≤n) (f : Grid) :
    weight m n (close f n) ≤ span (colWt m f) (-1) (n+2) := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, n=k+2 := ⟨n-2,by omega⟩
  let N : Int := ((k+2:Nat):Int)
  let g := close f (k+2)
  have hfirst (i : Int) : g i 0 = (f i 0).join (f i N) := by simp [g,close,edgeCol,N]
  have hlast (i : Int) : g i (N-1) = (f i (N-1)).join (f i (-1)) := by
    change edgeCol f N i ((N-1)%N) = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp [edgeCol, show N-1≠0 by omega]
  have hint (i j : Int) (l : 1≤j) (h : j < 1+k) : g i j = f i j := by
    change edgeCol f N i (j%N) = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp [edgeCol,show j≠0 by omega, show j≠N-1 by omega]
  have a : colWt m g 0 ≤ colWt m f 0 + colWt m f N := by
    unfold colWt; rw [← span_add]; apply span_mono; intro i _ _; rw [hfirst]; apply Lamp.wt_join
  have b : colWt m g (N-1) ≤ colWt m f (N-1) + colWt m f (-1) := by
    unfold colWt; rw [← span_add]; apply span_mono; intro i _ _; rw [hlast]; apply Lamp.wt_join
  have c : span (colWt m g) 1 k = span (colWt m f) 1 k := by
    apply span_congr; intro j lj hj; apply span_congr; intro i _ _; rw [hint i j lj hj]
  change span (colWt m g) 0 (k+2) ≤ _
  rw [span_ends (colWt m f) (-1) (k+2),span_ends (colWt m g) 0 k]
  rw [show (-1:Int)+1=0 by decide, span_ends (colWt m f) 0 k]
  change colWt m g 0 + span (colWt m g) 1 k + colWt m g (0+k+1) ≤ _
  rw [c, show (0:Int)+k+1 = N-1 by omega, show (-1:Int)+((k+2:Nat):Int)+1=N by omega]
  rw [show (0:Int)+1=1 by decide]
  omega

/-- An actual labelling with the claimed upper budget, for all dimensions. -/
theorem upper (m n : Nat) (hm : 3≤m) (hn : 3≤n) :
    Valid m n (close (strip m) n) ∧ weight m n (close (strip m) n) ≤ (((n:Int)+2)*t m)/2 := by
  refine ⟨close_valid m n hn _ (strip_rows m) (strip_valid m hm), ?_⟩
  have h := close_weight m n hn (strip m)
  rw [strip_span] at h; simpa using h
end Rainbow
