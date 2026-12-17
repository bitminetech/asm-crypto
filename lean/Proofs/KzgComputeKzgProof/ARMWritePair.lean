import Proofs.KzgBlobToPoly.ARMInput
import Proofs.KzgComputeKzgProof.ARMWriteRun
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

def encodeLimit := 268

variable {t : State} {d : Invocation rom base t size}
theorem write_pair (a : Writing c u) (b : Writing d v)
    (env : Environment rom base s size) (other : Environment rom base t size) (tick : Nat)
    (areas : buffers s size = buffers t size) (stack : localStack s = localStack t)
    (link : u.readReg64 .lr = v.readReg64 .lr) :
    ∃ es x y , es.length ≤ encodeLimit ∧
      WriteRun a env tick es x ∧
      WriteRun b other tick es y := by
  have same : Crypto.Kzg.FrToBytes.ARM64.SamePublic a.caller b.caller := by
    refine ⟨a.call.stack.trans (stack.trans b.call.stack.symm),?_,?_,link⟩
    · exact a.args.input.trans ((congrArg (fun z => z.value.base) areas).trans b.args.input.symm)
    · exact a.args.output.trans ((congrArg (fun z => z.answer.base) areas).trans b.args.output.symm)
  obtain ⟨es,x,y,p,q⟩ := Crypto.Kzg.FrToBytes.ARM64.point_pair a.caller b.caller
    (a.context env tick) (b.context other tick) same
  exact ⟨es,x,y,p.bound,encode_adapt a env tick p,
    encode_adapt b other tick q⟩

#print axioms write_pair

end Crypto.Kzg.ComputeKzgProof.ARM64
