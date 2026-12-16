import EthLib.Cryptography.Kzg.Cells

set_option autoImplicit false
namespace Crypto.Kzg.ComputeCells
open EthLib.Cryptography.Kzg (Blob Cell computeCells)

def required : Nat := 2097152

/-- Check the scratch extent before loading the first field element. -/
def reference (capacity : Nat) (blob : Blob) : BitVec 64 × Option (Array Cell) :=
  if capacity < required then (1, none)
  else match computeCells blob with
    | .error _ => (10, none)
    | .ok cells => (0, some cells)

end Crypto.Kzg.ComputeCells
