import Proofs.KzgBlobToKzgCommitment.ARMEncoded
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}


variable {t : State} {d : Invocation rom base t size}
theorem encode_pair (a : Encoding c u) (b : Encoding d v)
    (env : Environment rom base s size) (other : Environment rom base t size) (tick : Nat)
    (areas : buffers s size = buffers t size) (stack : localStack s = localStack t)
    (link : u.readReg64 .lr = v.readReg64 .lr) :
    ∃ es x y , es.length ≤ encodeBound ∧
      Encoded a env tick es x ∧
      Encoded b other tick es y := by
  have same : Crypto.BlsG1Compress.ARM64.SamePublic u v := by
    refine ⟨a.call.stack.trans (stack.trans b.call.stack.symm),?_,?_,link⟩
    · exact a.args.point.trans ((congrArg (fun z => z.point.base) areas).trans b.args.point.symm)
    · exact a.args.output.trans ((congrArg (·.dest) areas).trans b.args.output.symm)
  obtain ⟨_,_,es,bound,left,right,p,q⟩ := Crypto.BlsG1Compress.ARM64.completed_pair
    (Crypto.BlsG1Compress.ARM64.clip a.caller) (Crypto.BlsG1Compress.ARM64.clip b.caller)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩
  obtain ⟨x,l⟩ := a.emit env tick left p
  obtain ⟨y,r⟩ := b.emit other tick right q
  exact ⟨es,x,y,bound,l,r⟩

#print axioms encode_pair

end Crypto.Kzg.BlobToKzgCommitment.ARM64
