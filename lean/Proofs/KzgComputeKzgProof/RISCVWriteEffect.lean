import Proofs.KzgComputeKzgProof.RISCVWritePair
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size}



open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.ExtendedCells (serialized)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Kzg (bytesToBlsField)
variable {e : Writing c u} {env : Environment rom base s size} {tick : Nat} {es : Trace} {m last : Machine}
    {board : ScalarBoard m} {state : StateAgrees m u}
    (run : WriteRun e env tick board state es last v)

private theorem scalar_bytes (x : CPU) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.RISCV64.readLimbs x.mem p).value = readBytes x.mem p 32 := by
  rw [← serialized]
  rfl

include run in
theorem WriteRun.value :
    readBytes v.mem (buffers s size).answer.base 32 =
    Crypto.Kzg.FrToBytes.referenceBytes (readBytes u.mem (buffers s size).value.base 32) := by
  have h : toLE 32 (Crypto.P256.ModAdd.RISCV64.readLimbs v.mem (Crypto.Kzg.FrToBytes.RISCV64.outputRegion u).base).value =
      Crypto.Kzg.FrToBytes.referenceBytes
        (toLE 32 (Crypto.P256.ModAdd.RISCV64.readLimbs u.mem (Crypto.Kzg.FrToBytes.RISCV64.inputRegion u).base).value) :=
    run.run.result.bytes
  rw [(encode_regions e.args).1,(encode_regions e.args).2,scalar_bytes,scalar_bytes] at h
  exact h

include run in
theorem WriteRun.proof_bytes (p : Address) (hp : (buffers s size).output.Contains p) :
    v.mem.cells p = u.mem.cells p := by
  apply run.keeps p (.inr (.inr (.inr (.inl hp))))
  rintro (out|stk)
  · rw [(encode_regions e.args).2] at out
    exact e.call.ready.outputAnswer p ⟨hp,out⟩
  · exact c.mapping.stackOutput p ⟨encode_inside e.call p stk,hp⟩

#print axioms WriteRun.value

end Crypto.Kzg.ComputeKzgProof.RISCV64
