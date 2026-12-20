import Lean
import Slice
namespace Chol.Packed
open Lean Meta Elab Term
private def unpack (a : ByteArray) (i : Nat) : Nat → Nat
  | 0 => a[i]!.toNat
  | k+1 => unpack a i k ||| (unpack a (i+2^k) k <<< (8*2^k))
set_option maxRecDepth 4096
set_option maxHeartbeats 0
elab "readPlanes" offset:num width:num count:num : term => do
  let a ← IO.FS.readBinFile "labels.bin"
  let mut blocks := #[]
  for j in [:count.getNat] do
    let mut planes := #[]
    for k in [:width.getNat] do
      let pos := (offset.getNat + width.getNat*j+k)*65536
      planes := planes.push (mkRawNatLit (unpack a pos 16))
    blocks := blocks.push (← mkListLit (mkConst ``Nat) planes.toList)
  mkListLit (mkApp (mkConst ``List [0]) (mkConst ``Nat)) blocks.toList
def ee : Table := fun z => (readPlanes 0 7 64).getD z []
def ff : Table := fun z => (readPlanes 448 11 64).getD z []
def ss : Table := fun z => (readPlanes 1152 12 64).getD z []
end Chol.Packed