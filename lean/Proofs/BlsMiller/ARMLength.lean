import Proofs.BlsMiller.ARMResources

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.BlsMiller.ARM64

theorem image_length (k : Bool) (i : Image k) :
    (program k 0#64 i).code.length = (extent k 0#64 i).bytes := by
  cases i with
  | main | multiply | neg => cases k <;> decide +kernel
  | addition h i => subst k; cases i <;> decide +kernel
  | subtract i => cases k <;> cases i <;> decide +kernel
  | scale i => cases k <;> cases i <;> decide +kernel
  | square i => cases k <;> cases i <;> decide +kernel
  | sum h i =>
    subst k
    cases i with
    | wrapper => decide +kernel
    | child j => cases j <;> decide +kernel

#print axioms image_length

end Crypto.BlsMiller.ARM64
