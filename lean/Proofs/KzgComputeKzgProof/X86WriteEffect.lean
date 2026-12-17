import Proofs.KzgComputeKzgProof.X86WritePair
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}



open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.ExtendedCells (serialized)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Kzg (bytesToBlsField)
variable {e : Writing c u} {env : Environment c} {tick : Nat} {es : Trace}
    (run : WriteRun e env tick es v)

private theorem scalar_bytes (x : Cpu) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.X86_64.readLimbs x.mem p).value = readBytes (Crypto.X86_64.byteView x.mem) p 32 := by
  rw [← serialized]
  simp only [residue,Crypto.P256.ModAdd.ARM64.readLimbs,Crypto.P256.ModAdd.X86_64.readLimbs,Crypto.X86_64.byteView_read64]

include run in
theorem WriteRun.value :
    readBytes (Crypto.X86_64.byteView v.mem) (buffers s size).answer.base 32 =
    Crypto.Kzg.FrToBytes.referenceBytes (readBytes (Crypto.X86_64.byteView u.mem) (buffers s size).value.base 32) := by
  have h : toLE 32 (Crypto.P256.ModAdd.X86_64.readLimbs v.mem (Crypto.Kzg.FrToBytes.X86_64.outputRegion u).base).value =
      Crypto.Kzg.FrToBytes.referenceBytes
        (toLE 32 (Crypto.P256.ModAdd.X86_64.readLimbs u.mem (Crypto.Kzg.FrToBytes.X86_64.inputRegion u).base).value) :=
    run.run.result.bytes
  rw [(encode_regions e.args).1,(encode_regions e.args).2,scalar_bytes,scalar_bytes] at h
  exact h

include run in
theorem WriteRun.proof_bytes (p : Address) (hp : (buffers s size).output.Contains p) :
    v.mem.read p = u.mem.read p := by
  apply run.keeps p (.inr (.inr (.inr (.inl hp))))
  rintro (stk|out)
  · exact c.mapping.stackOutput p ⟨encode_inside e.call p stk,hp⟩
  · rw [(encode_regions e.args).2] at out
    exact e.call.ready.outputAnswer p ⟨hp,out⟩

#print axioms WriteRun.value

end Crypto.Kzg.ComputeKzgProof.X86_64
