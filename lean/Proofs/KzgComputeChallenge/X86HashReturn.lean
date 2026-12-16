import Proofs.KzgComputeChallenge.X86HashKeep

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def Digest (s v : Cpu) (size : Nat) :=
  toLE 32 (readLimbs v.mem (buffers s size).digest.base).value =
    Crypto.Kzg.Challenge.referenceBytes (inputBlob s) (commitment s)

theorem resume_hash {image : HashImage} {load : HashLoad image c}
    {env : Environment c}  {events : Trace} (a : Hashing c u)
    (run : HashRun load a env tick events v) :
    Digest s v size ∧ Resume s s v ∧ v.rip = base + 128#64 ∧
    v.regs.get .r13 = (buffers s size).output.base ∧ v.regs.get .r14 = (buffers s size).poly.base := by
  have result := run.result
  have sp : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack]
    change u.regs.get .rsp + 8#64 = _
    rw [a.args.stack,localStack]
    bv_decide
  refine ⟨?_,a.anchor.after ⟨sp,result.live,congrArg Prod.fst result.platform⟩,
    result.returned.trans a.link,(result.saved 3).trans a.dest,(result.saved 4).trans a.poly⟩
  unfold Digest
  rw [← a.args.result_area]
  exact result.value

#print axioms resume_hash
end Crypto.Kzg.ComputeChallenge.X86_64
