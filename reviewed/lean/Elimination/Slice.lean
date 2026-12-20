import Solver
namespace Chol.Packed
open Cert
abbrev W := List Nat
def ones (b : Nat) := ((1:Nat) <<< (2^b)) - 1
def stripe : Nat → Nat → Nat
  | 0, _ => 0
  | b+1, x =>
    if x = b then ones b <<< (2^b)
    else let r := stripe b x; r ||| (r <<< (2^b))
def flags (b z x : Nat) := if x < b then stripe b x else if z.testBit (x-b) then ones b else 0
def mat (g : Rows) (b z : Nat) : Nat → Nat → Nat → Nat
  | 0, i, j => if (g i).testBit j then ones b else 0
  | k+1, i, j =>
    let a := mat g b z k
    a i j ||| ((flags b z k &&& a k i) &&& a k j)
def inc (a : Nat) : W → W
  | [] => if a = 0 then [] else [a]
  | v::vs => (v ^^^ a)::inc (v &&& a) vs
def plus : W → W → W
  | [], y => y
  | x, [] => x
  | a::x, b::y => (a ^^^ b)::inc (a &&& b) (plus x y)
def times (x : W) : W → W
  | [] => []
  | b::y => plus (x.map (· &&& b)) (0::times x y)
def degree (g : Rows) (b z n x : Nat) : W :=
  (List.range n).foldr (fun j w => (inc (if j = x then 0 else
    mat g b z n x j &&& (ones b ^^^ flags b z j)) w)) []
def cmp (mask : Nat) : W → W → Nat → Nat
  | [], _, c => c
  | a::as, bs, c =>
    let b := bs.headD 0
    cmp mask as bs.tail (((mask ^^^ a) &&& b) ||| ((mask ^^^ (a ^^^ b)) &&& c))
def bad (mask : Nat) (a b : W) := cmp mask (a ++ List.replicate b.length 0) b
abbrev Table := Nat → W
def next (L : Table) (b z x : Nat) :=
  if x < b then (L z).map (· >>> (2^x)) else L (2^(x-b)+z)
def verify (g : Rows) (b z n x : Nat) (e f s : Table) : Nat :=
  let d := degree g b z n x
  let u := inc (ones b) d
  let l := times u u
  let h := plus (plus d (0::0::0::0::d)) l
  let c := fun (w : Table) (v : W) => bad (ones b) (plus (w z) v) (next w b z x) 0
  (ones b ^^^ flags b z x) &&& (c e d ||| c f l ||| c s h)
def block (g : Rows) (b z n : Nat) (e f s : Table) : Bool :=
  (List.range n).all fun x => verify g b z n x e f s == 0
end Chol.Packed