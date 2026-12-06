module

public import Std

@[expose] public section

/-! Integer evidence for the two-parameter signed quartic.

An endpoint `k` denotes `k / 2^180`. A witness supplies two intervals per
instruction, one for the parameter square and one for its centre. Multiplication
uses all four corner products; reciprocal is accepted only on one side of zero.
Each argument index must precede the instruction which uses it.
-/

namespace KrylovAnalysis.Mixed

def scale : Int := 2^180

structure Band where
  lo : Int
  hi : Int
  deriving Inhabited, Repr

inductive Op
  | input (i : Nat)
  | const (num : Int) (den : Nat)
  | neg (i : Nat)
  | add (i j : Nat)
  | mul (i j : Nat)
  | inv (i : Nat)
  deriving Inhabited, Repr

structure Row where
  op : Op
  whole : Band
  center : Band
  deriving Inhabited, Repr

def valid (inputs : Array Band) (src : Nat → Band) (k : Nat) (op : Op) (b : Band) : Bool :=
  b.lo ≤ b.hi && match op with
  | .input i => i < inputs.size && b.lo ≤ inputs[i]!.lo && inputs[i]!.hi ≤ b.hi
  | .const n d => 0 < d && b.lo * d ≤ n * scale && n * scale ≤ b.hi * d
  | .neg i => i < k && b.lo ≤ -(src i).hi && -(src i).lo ≤ b.hi
  | .add i j => i < k && j < k && b.lo ≤ (src i).lo + (src j).lo &&
      (src i).hi + (src j).hi ≤ b.hi
  | .mul i j =>
      let p := src i
      let q := src j
      let contains := fun (x : Int) => b.lo * scale ≤ x && x ≤ b.hi * scale
      i < k && j < k && contains (p.lo*q.lo) && contains (p.lo*q.hi) &&
        contains (p.hi*q.lo) && contains (p.hi*q.hi)
  | .inv i =>
      let p := src i
      let d := scale*scale
      i < k && ((0 < p.lo && 0 ≤ b.lo && 0 ≤ b.hi && b.lo * p.hi ≤ d && d ≤ b.hi * p.lo) ||
                (p.hi < 0 && b.lo ≤ 0 && b.hi ≤ 0 && d ≤ b.lo * p.hi && b.hi * p.lo ≤ d))

def checkRow (whole center : Array Band) (row : Nat → Row) (k : Nat) (r : Row) : Bool :=
  valid whole (fun i => (row i).whole) k r.op r.whole &&
  valid center (fun i => (row i).center) k r.op r.center

def checkBlock (whole center : Array Band) (row : Nat → Row) (start : Nat)
    (chunk : Array Row) : Bool :=
  (Array.range chunk.size).all fun i => checkRow whole center row (start+i) chunk[i]!

def checkAll (whole center : Array Band) (row : Nat → Row) (n : Nat) : Bool :=
  (Array.range n).all fun i => checkRow whole center row i (row i)

def magnitude (b : Band) : Int := max (absInt b.lo) (absInt b.hi)
where absInt (x : Int) : Int := if x < 0 then -x else x

def checkResults (row : Nat → Row) (ranges : Array (Nat × Int × Nat × Int × Nat))
    (nonzero negative drift : Array Nat) (defect : Array (Nat × Nat)) : Bool :=
  ranges.all (fun (i,l,ld,h,hd) => let b := (row i).whole
    0 < ld && 0 < hd && l*scale < b.lo*ld && b.hi*hd < h*scale) &&
  nonzero.all (fun i => let b := (row i).whole; b.hi < 0 || 0 < b.lo) &&
  negative.all (fun i => (row i).whole.hi < 0) &&
  drift.all (fun i => magnitude (row i).center * 10^26 < scale) &&
  defect.all (fun (i,j) => (magnitude (row i).whole + magnitude (row j).whole) * 10^4 < scale)

/-- Numerator with common positive denominator `100^7 * scale^8` of the
polynomial `P(t)Q(t) - level` at `t/scale, q/scale`. -/
def levelNumerator (t q level : Int) : Int :=
  let roots : List Int := [-380,-230,-185,-34,67,150,220]
  (roots.map (fun r => 100*t - r*scale)).prod * (t-q) - level * 100^7 * scale^8

def checkBrackets (inp : Array Band) : Bool :=
  inp.size == 18 && let q := inp[1]!
  (Array.range 16).all fun j =>
    let b := inp[j+2]!
    let level : Int := if j < 8 then 1 else -1
    let f := fun t z => levelNumerator t z level
    let leftNeg := f b.lo q.lo < 0 && f b.lo q.hi < 0
    let leftPos := 0 < f b.lo q.lo && 0 < f b.lo q.hi
    let rightNeg := f b.hi q.lo < 0 && f b.hi q.hi < 0
    let rightPos := 0 < f b.hi q.lo && 0 < f b.hi q.hi
    b.lo < b.hi && (j % 8 == 7 || b.hi < inp[j+3]!.lo) &&
      ((leftNeg && rightPos) || (leftPos && rightNeg))

/-- The centre and endpoints of the quartic crossing box have common denominator `10^30`. The
radius is `10^(-23)`. -/
def checkParameters (whole center : Array Band) : Bool :=
  let nums : Array Int := #[13569991992795430612331174557944,3854467231771937956458402849651]
  (Array.range 2).all fun j =>
    let m := nums[j]!
    whole[j]!.lo * 10^30 ≤ (m-10^7)*scale && (m+10^7)*scale ≤ whole[j]!.hi * 10^30 &&
    center[j]!.lo * 10^30 ≤ m*scale && m*scale ≤ center[j]!.hi * 10^30

end KrylovAnalysis.Mixed
