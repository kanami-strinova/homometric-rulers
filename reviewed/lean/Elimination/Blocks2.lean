import LabelData
namespace Chol.Packed
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem chunk16 : block Cert.graph 19 16 25 ee ff ss = true := by decide +kernel
#print axioms chunk16
theorem chunk17 : block Cert.graph 19 17 25 ee ff ss = true := by decide +kernel
#print axioms chunk17
theorem chunk18 : block Cert.graph 19 18 25 ee ff ss = true := by decide +kernel
#print axioms chunk18
theorem chunk19 : block Cert.graph 19 19 25 ee ff ss = true := by decide +kernel
#print axioms chunk19
theorem chunk20 : block Cert.graph 19 20 25 ee ff ss = true := by decide +kernel
#print axioms chunk20
theorem chunk21 : block Cert.graph 19 21 25 ee ff ss = true := by decide +kernel
#print axioms chunk21
theorem chunk22 : block Cert.graph 19 22 25 ee ff ss = true := by decide +kernel
#print axioms chunk22
theorem chunk23 : block Cert.graph 19 23 25 ee ff ss = true := by decide +kernel
#print axioms chunk23
end Chol.Packed
