import Proofs.KzgComputeKzgProof.ARMWritePair
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}



open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.ExtendedCells (serialized)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Kzg (bytesToBlsField)
variable {e : Writing c u} {env : Environment rom base s size} {tick : Nat} {es : Trace}
    (run : WriteRun e env tick es v)

private theorem scalar_bytes (x : State) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.ARM64.readLimbs x.mem p).value = readBytes x.mem p 32 := by
  rw [← serialized]
  rfl

include run in
theorem WriteRun.value :
    readBytes v.mem (buffers s size).answer.base 32 =
    Crypto.Kzg.FrToBytes.referenceBytes (readBytes u.mem (buffers s size).value.base 32) := by
  have h : toLE 32 (Crypto.P256.ModAdd.ARM64.readLimbs v.mem (Crypto.Kzg.FrToBytes.ARM64.outputRegion u).base).value =
      Crypto.Kzg.FrToBytes.referenceBytes
        (toLE 32 (Crypto.P256.ModAdd.ARM64.readLimbs u.mem (Crypto.Kzg.FrToBytes.ARM64.inputRegion u).base).value) :=
    run.run.result.bytes
  rw [(encode_regions e.args).1,(encode_regions e.args).2,scalar_bytes,scalar_bytes] at h
  exact h

include run in
theorem WriteRun.proof_bytes (p : Address) (hp : (buffers s size).output.Contains p) :
    v.mem.cells p = u.mem.cells p := by
  apply run.keeps p (.inr (.inr (.inr (.inl hp))))
  rintro (stk|out)
  · exact c.mapping.stackOutput p ⟨encode_inside e.call p stk,hp⟩
  · rw [(encode_regions e.args).2] at out
    exact e.call.ready.outputAnswer p ⟨hp,out⟩

#print axioms WriteRun.value

end Crypto.Kzg.ComputeKzgProof.ARM64
