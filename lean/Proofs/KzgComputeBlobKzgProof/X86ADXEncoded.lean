import Proofs.KzgComputeBlobKzgProof.X86ADXEncoding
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

local instance encodedProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨true⟩

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (readPoint)
open private realize from Proofs.BlsG1Compress.X86ADXEqual

def encodeBound := Crypto.BlsG1Compress.X86_64.ADX.instructionBound

structure Encoded (e : Encoding c u) (env : Environment c) (tick : Nat)
     (es : Trace) (v : Cpu) : Prop where
  path : Crypto.BlsG1Compress.X86_64.ADX.Scheduled e.caller (e.context env tick) es v
  allowed : Allowed rom profile base s size es
  intact : Intact c v
  idle : Idle c v
  y : v.regs.get .r15 = u.regs.get .r15
  offset : v.regs.get .r13 = u.regs.get .r13
  value : ∀ p, (buffers s size).value.Contains p → (Crypto.X86_64.byteView v.mem).cells p = (Crypto.X86_64.byteView u.mem).cells p
  resume : Resume s u v
  pc : v.rip = u.mem.readSize .q (u.regs.get .rsp)
  bytes : (readWords (Crypto.X86_64.byteView v.mem) (buffers s size).output.base).bytes =
    Crypto.BlsG1Compress.reference (readPoint (Crypto.X86_64.byteView u.mem) (buffers s size).point.base)

namespace Encoding
variable (e : Encoding c u)

theorem emit (env : Environment c) (tick : Nat)

    {x : Cpu} {es : Trace}
    (run : Crypto.X86_64.Linked.LinkedReplay (Crypto.BlsG1Compress.X86_64.ADX.linked (compressBase base) (Crypto.BlsG1Compress.X86_64.ADX.affineEntry e.caller.cpu)) (Crypto.BlsG1Compress.X86_64.ADX.callAuthority e.caller) e.caller.cpu es x)
    (serial : Crypto.BlsG1Compress.X86_64.ADX.SerialResult e.caller.cpu x) :
    ∃ v, Encoded e env tick es v := by
  obtain ⟨out,sched,result,rights⟩ := realize e.caller (e.context env tick) run serial
  have keep (p : Address) (hit : (scope rom profile base s size).protected p)
      (off : ¬(Crypto.BlsG1Compress.X86_64.ADX.scope (compressBase base) u).exclusive p) :
      out.mem.read p = u.mem.read p := by
    apply Crypto.Kzg.ComputeCells.X86_64.linked_keeps sched.1 (Crypto.Kzg.ComputeCells.X86_64.nested_holds env tick e.route hit)
    exact fun i hi w => off ((rights i hi).2.1 p w)
  have sameValue (p : Address) (hit : (buffers s size).value.Contains p) :
      (Crypto.X86_64.byteView out.mem).cells p = (Crypto.X86_64.byteView u.mem).cells p := by
    have owned := e.call.ready.value_inside p hit
    apply Crypto.Kzg.FrPow.X86_64.same_cell_of_read
    apply keep p (.inr (.inr (.inl owned)))
    rintro (out | stk)
    · rw [(compress_regions e.args).2] at out
      exact e.call.ready.outputScratch p ⟨out,owned⟩
    · exact c.mapping.stackStorage p ⟨compress_inside e.call p stk,owned⟩
  have intact := e.intact keep
  have idle : Idle c out := by
    exact ⟨intact⟩
  have stack : out.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    have st : out.regs.get .rsp = u.regs.get .rsp + 8#64 := result.stack
    rw [st,e.call.stack,localStack]
    bv_kernel
  refine ⟨out,sched,fun i hi => e.route.widen (rights i hi),intact,
    idle,result.saved 5,result.saved 3,sameValue,
    ⟨stack,result.live,(congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) result.platform)⟩,
    result.returns,?_⟩
  have bytes : (Crypto.BlsFpMul.X86_64.readLimbs out.mem (Crypto.BlsG1Compress.X86_64.ADX.output u).base).bytes =
      Crypto.BlsG1Compress.reference (Crypto.BlsG1Compress.X86_64.ADX.point u) := result.bytes
  have point : Crypto.BlsG1Compress.X86_64.ADX.point u = readPoint (Crypto.X86_64.byteView u.mem) (buffers s size).point.base := by
    rw [← e.args.point]
    exact Crypto.BlsSkToPk.X86_64.ADX.point_read u
  rw [(compress_regions e.args).2,point] at bytes
  simpa only [readWords,Crypto.X86_64.byteView_read64,Crypto.BlsFpMul.X86_64.readLimbs] using bytes

end Encoding
#print axioms Encoding.emit

end Crypto.Kzg.ComputeBlobKzgProof.X86_64.ADX
