import Proofs.KzgComputeBlobKzgProof.X86ADXEncoded
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64.ADX

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

local instance pairProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨true⟩

variable {t : Cpu} {d : Invocation rom profile base t size}
theorem encode_pair (a : Encoding c u) (b : Encoding d v)
    (env : Environment c) (other : Environment d) (tick : Nat)
    (areas : buffers s size = buffers t size) (stack : localStack s = localStack t)
    (link : u.mem.readSize .q (u.regs.get .rsp) = v.mem.readSize .q (v.regs.get .rsp)) :
    ∃ es x y , es.length ≤ encodeBound ∧
      Encoded a env tick es x ∧
      Encoded b other tick es y := by
  have same : Crypto.BlsG1Compress.X86_64.ADX.SamePublic u v := by
    refine ⟨a.call.stack.trans (stack.trans b.call.stack.symm),?_,?_,link⟩
    · exact a.args.point.trans ((congrArg (fun z => z.point.base) areas).trans b.args.point.symm)
    · exact a.args.output.trans ((congrArg (·.dest) areas).trans b.args.output.symm)
  obtain ⟨_,_,es,bound,left,right,p,q⟩ := Crypto.BlsG1Compress.X86_64.ADX.completed_pair
    (Crypto.BlsG1Compress.X86_64.ADX.clip a.caller) (Crypto.BlsG1Compress.X86_64.ADX.clip b.caller)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩
  obtain ⟨x,l⟩ := a.emit env tick left p
  obtain ⟨y,r⟩ := b.emit other tick right q
  exact ⟨es,x,y,bound,l,r⟩

#print axioms encode_pair

end Crypto.Kzg.ComputeBlobKzgProof.X86_64.ADX
