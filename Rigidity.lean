import Std

/- Finite cyclic lower bound. Only the core ordered-ring interface is used.
   All sums below are unnormalised sums over one period. -/
open Std Lean.Grind
namespace CyclicRigidity

variable {R : Type} [CommRing R]

private def flux (p : R) := p^2 - 2*p

theorem energyEdge (a t p u : R)
    (ht : (1+a)*t = 1-a) (hp : p + a*u = 1-a) :
    4*(t-p) = t*(p-u)^2 + flux p - flux u := by
  have h : p + u = t*(2-(p-u)) := calc
    p + u = (1-a)*(1+u) := by grind
    _ = ((1+a)*t)*(1+u) := by rw [ht]
    _ = t*((1+a)*(1+u)) := by grind
    _ = t*(2-(p-u)) := by congr 1 <;> grind
  have htel := congrArg (fun z => (p-u)*z) h
  unfold flux
  grind

theorem transfer (a b p u v : R)
    (hp : p + a*u = 1-a) (hu : u + b*v = 1-b) :
    2*(b-a) = (1+b)*(p-u) + b*(1+a)*(u-v) := by
  have h₁ := congrArg (fun z => (1+b)*z) hp
  have h₂ := congrArg (fun z => (1+a)*z) hu
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem edgeSquare (r a b x y : R)
    (ha : 0 ≤ a) (har : a ≤ r) (hb : 0 ≤ b) (hbr : b ≤ r) :
    ((1+b)*x+b*(1+a)*y)^2 ≤ (1+r)^3*(x^2 + r*y^2) := by
  let A := 1+b
  let B := b*(1+a)
  let s := 1+r
  have hA : 0 ≤ A := by dsimp [A]; grind
  have hB : 0 ≤ B := OrderedRing.mul_nonneg hb (by grind)
  have hS : 0 ≤ s := by dsimp [s]; grind
  have hAS : A ≤ s := by dsimp [A,s]; grind
  have hBS : B ≤ r*s := by
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (show 1+a ≤ s by dsimp [s]; grind) hb
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hbr hS
    exact le_trans h₁ h₂
  have hsum : A+B ≤ s^2 := by
    have h : s+r*s = s^2 := by dsimp [s]; grind
    grind
  have hx := OrderedRing.sq_nonneg (a := x)
  have hy := OrderedRing.sq_nonneg (a := y)
  have hxy := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hA hB)
    (OrderedRing.sq_nonneg (a := x-y))
  have hweight : 0 ≤ A*x^2+B*y^2 :=
    by
      have := OrderedRing.mul_nonneg hA hx
      have := OrderedRing.mul_nonneg hB hy
      grind
  have htotal := OrderedRing.mul_le_mul_of_nonneg_right hsum hweight
  have hpart : A*x^2+B*y^2 ≤ s*x^2+(r*s)*y^2 := by
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hAS hx
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hBS hy
    grind
  have hlast := OrderedRing.mul_le_mul_of_nonneg_left hpart (OrderedRing.sq_nonneg (a := s))
  change (A*x+B*y)^2 ≤ s^3*(x^2+r*y^2)
  calc
    _ ≤ (A+B)*(A*x^2+B*y^2) := by grind
    _ ≤ s^2*(A*x^2+B*y^2) := htotal
    _ ≤ s^2*(s*x^2+(r*s)*y^2) := hlast
    _ = _ := by grind

private theorem weightLower (a t r : R) (ha : 0 ≤ a) (har : a ≤ r)
    (ht : (1+a)*t = 1-a) : 1-r ≤ (1+r)*t := by
  have h : (1+a)*((1+r)*t-(1-r)) = 2*(r-a) := calc
    _ = (1+r)*((1+a)*t) - (1+a)*(1-r) := by grind
    _ = _ := by rw [ht]; grind
  apply Classical.byContradiction
  intro hneg
  have hn : (1+r)*t-(1-r) < 0 := by grind
  have := OrderedRing.mul_neg_of_pos_of_neg (show 0 < 1+a by grind) hn
  grind

private def correction (r p u : R) :=
  (1+r)^5 * flux p + (1-r)*(1+r)^3*r*(p-u)^2

private theorem localBound (r a b t p u v : R) (hr : r < 1)
    (ha : 0 ≤ a) (har : a ≤ r) (hb : 0 ≤ b) (hbr : b ≤ r)
    (ht : (1+a)*t = 1-a) (hp : p+a*u = 1-a) (hu : u+b*v = 1-b) :
    4*(1-r)*(b-a)^2 ≤ 4*(1+r)^5*(t-p) + correction r u v - correction r p u := by
  let x := p-u
  let y := u-v
  have he := energyEdge a t p u ht hp
  have hq := transfer a b p u v hp hu
  have h : (2*(b-a))^2 ≤ (1+r)^3*(x^2 + r*y^2) := by
    rw [hq]
    exact edgeSquare r a b x y ha har hb hbr
  have hfirst := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ 1-r by grind)
  have hk := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := (1+r)^2))
    (OrderedRing.sq_nonneg (a := x))
  have hsecond := OrderedRing.mul_le_mul_of_nonneg_right (weightLower a t r ha har ht) hk
  have hthird := congrArg (fun z => (1+r)^5*z) he
  unfold correction
  dsimp [x,y] at *
  grind

def total (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => total f n + f n

/-- The main lower estimate on a closed chain of any finite length.
    The endpoint conditions simply identify the sites used across the seam. -/
theorem cyclicBound (n : Nat) (r : R) (q t p : Nat → R) (hr : r < 1)
    (h0 : ∀ i, 0 ≤ q i) (hcap : ∀ i, q i ≤ r)
    (ht : ∀ i, (1+q i)*t i = 1-q i)
    (hp : ∀ i, p i + q i * p (i+1) = 1-q i)
    (close : p n = p 0) (nextClose : p (n+1) = p 1) :
    (1-r)*total (fun i => (q (i+1)-q i)^2) n ≤
      (1+r)^5*total (fun i => t i-p i) n := by
  let v := fun i => (q (i+1)-q i)^2
  let e := fun i => t i-p i
  let g := fun i => correction r (p i) (p (i+1))
  have partialBound (m : Nat) :
      4*(1-r)*total v m ≤ 4*(1+r)^5*total e m + g m - g 0 := by
    induction m with
    | zero => simp only [total]; grind
    | succ m ih =>
      have h : 4*(1-r)*v m ≤ 4*(1+r)^5*e m + g (m+1) - g m :=
        localBound r (q m) (q (m+1)) (t m) (p m) (p (m+1)) (p (m+2)) hr
          (h0 m) (hcap m) (h0 (m+1)) (hcap (m+1)) (ht m) (hp m) (hp (m+1))
      simp only [total]
      grind
  have h := partialBound n
  have hg : g n = g 0 := by simp [g,close,nextClose]
  change (1-r)*total v n ≤ (1+r)^5*total e n
  grind

#print axioms energyEdge
#print axioms transfer
#print axioms cyclicBound
end CyclicRigidity
