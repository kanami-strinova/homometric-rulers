import Lean
import SliceSound
namespace Chol.Packed.Small
open Lean Meta Elab Term
private def unpack (a : ByteArray) (i : Nat) : Nat → Nat
  | 0 => a[i]!.toNat
  | k+1 => unpack a i k ||| (unpack a (i+2^k) k <<< (8*2^k))
set_option maxRecDepth 4096
set_option maxHeartbeats 0
elab "smallPlanes" offset:num width:num count:num : term => do
  let a ← IO.FS.readBinFile "short.bin"
  let mut blocks := #[]
  for j in [:count.getNat] do
    let mut planes := #[]
    for k in [:width.getNat] do
      let pos := (offset.getNat + width.getNat*j+k)*32768
      planes := planes.push (mkRawNatLit (unpack a pos 15))
    blocks := blocks.push (← mkListLit (mkConst ``Nat) planes.toList)
  mkListLit (mkApp (mkConst ``List [0]) (mkConst ``Nat)) blocks.toList
def smallE : Table := fun z => (smallPlanes 0 7 1).getD z []
def smallF : Table := fun z => (smallPlanes 7 9 1).getD z []
def smallS : Table := fun z => (smallPlanes 16 11 1).getD z []
open Cert
def rows18 := [16418,3081,135264,82050,70656,325,8740,172040,3104,6208,16658,33538,532,16576,9225,198784,163864,98436]
def g := data rows18
lemma sym18 : Sym (edge g) := sym (l := rows18) (by decide +kernel)
set_option maxRecDepth 20000
theorem full18 : passed g 18 18 smallE smallF smallS := by
  intro z hz
  have eq : z = 0 := by change z < 1 at hz; omega
  subst z
  decide +kernel

#print axioms full18
end Chol.Packed.Small