import Proofs.KzgBlobToPoly.ARMInput
import Proofs.KzgComputeKzgProof.X86WriteRun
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

def encodeLimit := Crypto.Kzg.FrToBytes.X86_64.stepBound

variable {t : Cpu} {d : Invocation rom profile base t size}
theorem write_pair (a : Writing c u) (b : Writing d v)
    (env : Environment c) (other : Environment d) (tick : Nat)
    (areas : buffers s size = buffers t size) (stack : localStack s = localStack t)
    (link : u.mem.readSize .q (u.regs.get .rsp) = v.mem.readSize .q (v.regs.get .rsp)) :
    ∃ es x y , es.length ≤ encodeLimit ∧
      WriteRun a env tick es x ∧
      WriteRun b other tick es y := by
  have same : Crypto.Kzg.FrToBytes.X86_64.SamePublic a.caller b.caller := by
    refine ⟨a.call.stack.trans (stack.trans b.call.stack.symm),?_,?_,link⟩
    · exact a.args.input.trans ((congrArg (fun z => z.value.base) areas).trans b.args.input.symm)
    · exact a.args.output.trans ((congrArg (fun z => z.answer.base) areas).trans b.args.output.symm)
  obtain ⟨es,x,y,p,q⟩ := Crypto.Kzg.FrToBytes.X86_64.point_pair a.caller b.caller
    (a.context env tick) (b.context other tick) same
  exact ⟨es,x,y,p.bound,encode_adapt a env tick p,
    encode_adapt b other tick q⟩

#print axioms write_pair

end Crypto.Kzg.ComputeKzgProof.X86_64
