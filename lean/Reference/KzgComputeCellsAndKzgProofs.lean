import EthLib.Cryptography.Kzg.Cells

set_option autoImplicit false
namespace Crypto.Kzg.ComputeCellsAndKzgProofs
open EthLib.Cryptography.Kzg (Blob Cell KZGProof TrustedSetup computeCellsAndKzgProofs)

def required : Nat := 2097152

/-- Check the scratch extent before loading the first field element. -/
def reference (capacity : Nat) (st : TrustedSetup) (blob : Blob) : BitVec 64 × Option (Array Cell × Array KZGProof) :=
  if capacity < required then (1, none)
  else match computeCellsAndKzgProofs st blob with
    | .error _ => (10, none)
    | .ok pair => (0, some pair)

end Crypto.Kzg.ComputeCellsAndKzgProofs
