import Proofs.KzgEvaluate.Iterations

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.BatchInverse (residue slot)
open Crypto.Kzg.FrInverse (encodeValue encode)
open Crypto.Kzg.QuotientInDomain (Generated read_scalar read_point encoded)
open EthLib.Cryptography.Bls (Fr)
open Crypto.KzgBitReversal (Index reversed)

/-- The first bit-reversed domain entry is the Montgomery unit. -/
theorem first_root {r : Request} {m : Arm64.Memory} (h : Generated r.roots m) :
    residue m (slot r.roots 0).base = encodeValue Fr.one := by
  let i : Index 12 := ⟨0,by decide⟩
  have value := read_point h i
  rw [Domain.reference_at,RootsOfUnity.reference_at] at value
  have index : (reversed 12 i).val = 0 := by decide +kernel
  rw [index,Fr.powNat_zero] at value
  rw [read_scalar,show Crypto.ChaCha20.readBytes m (slot r.roots 0).base 32 = encode Fr.one from value,encoded]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem inverse_width : encodeValue (Fr.ofNat 4096).inverse = 2^244 := by decide +kernel

#print axioms inverse_width
end Crypto.Kzg.Evaluate
