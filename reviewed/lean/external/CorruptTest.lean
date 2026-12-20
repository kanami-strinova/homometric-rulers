import LabelData
namespace Chol.Packed
set_option maxRecDepth 20000
set_option maxHeartbeats 0
-- Bit 1 in plane 6 corresponds to adding 64 at the singleton {0}.
def perturbed (z : Nat) : W := if z = 0 then (ee z).modify 6 (· ^^^ 2) else ee z
theorem rejects : (verify Cert.graph 19 0 25 0 perturbed ff ss).testBit 0 = true := by
  decide +kernel
#print axioms rejects
end Chol.Packed