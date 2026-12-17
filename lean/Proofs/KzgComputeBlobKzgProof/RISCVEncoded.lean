import Proofs.KzgComputeKzgProof.RISCVGrants
import Proofs.KzgComputeBlobKzgProof.RISCVEncoding
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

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


open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsSkToPk.RISCV64 (shifted held_compress)

def encodeBound := Crypto.BlsG1Compress.RISCV64.instructionBound

structure Encoded (e : Encoding c u) (env : Environment rom base s size) (tick : Nat)
     {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u) (es : Trace) (last : Machine) (v : CPU) : Prop where
  path : Crypto.BlsG1Compress.RISCV64.PhysicalCompression (c := e.caller) (e.context env tick board state) es v last
  allowed : Allowed rom base s size es
  intact : Intact c v
  idle : Idle c v
  y : v.reg 22#5 = u.reg 22#5
  offset : v.reg 24#5 = u.reg 24#5
  value : ∀ p, (buffers s size).value.Contains p → v.mem.cells p = u.mem.cells p
  resume : Resume s u v
  pc : v.pc = u.reg 1#5
  bytes : (readWords v.mem (buffers s size).output.base).bytes =
    Crypto.BlsG1Compress.reference (readPoint u.mem (buffers s size).point.base)
  agrees : StateAgrees last v
  system : SystemRegistersAgree m last

namespace Encoding
variable (e : Encoding c u)

theorem emit (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u)
    {parts : Crypto.BlsG1Compress.RISCV64.Events} {x y z : CPU}
    (run : Crypto.BlsG1Compress.RISCV64.SerialPath (Crypto.BlsG1Compress.RISCV64.clip e.caller) parts x y z) :
    ∃ last v, Encoded e env tick board state parts.all last v := by
  let ctx := e.context env tick board state
  obtain ⟨out,sched,result⟩ := Crypto.BlsG1Compress.RISCV64.realize_ambient e.caller ctx run
  have hold := held_compress (ctx := ctx) (env := shifted env.schedule tick) e.route.protects rfl sched.1
  have rights (i) (hi : i ∈ parts.all) (a) (ha : a ∈ i) :
      Crypto.Baseline.CallAccess (Crypto.BlsG1Compress.RISCV64.scope (compressBase base) u) (Crypto.RISCV64.memoryEvent a) := run.borrowed i hi a ha
  have keep (p : Address) (hit : (scope rom base s size).protected p)
      (off : ¬(Crypto.BlsG1Compress.RISCV64.scope (compressBase base) u).exclusive p) :
      out.mem.cells p = u.mem.cells p := by
    exact hold p hit (fun i hi a ha w => off ((rights i hi a ha).2.1 p w))

  have sameValue (p : Address) (hit : (buffers s size).value.Contains p) :
      out.mem.cells p = u.mem.cells p := by
    have owned := e.call.ready.value_inside p hit
    apply keep p (.inr (.inr (.inl owned)))
    rintro (out | stk)
    · rw [(compress_regions e.args).2] at out
      exact e.call.ready.outputScratch p ⟨out,owned⟩
    · exact c.mapping.stackStorage p ⟨compress_inside e.call p stk,owned⟩
  have intact := e.intact keep
  have idle : Idle c out := by
    have perm := Crypto.BlsSkToPk.RISCV64.grants_compress (ctx := ctx)
      (env := shifted env.schedule tick) e.route.protects rfl sched.1
    exact ⟨intact,fun p hp => (perm p hp).1 (e.call.read p hp),
      fun p hp => (perm p (.inr hp)).2 (e.call.write p hp)⟩
  obtain ⟨last,actual,agree,sys⟩ := Crypto.BlsG1Compress.RISCV64.physical_compression sched.1
  refine ⟨last,out,actual,fun i hi a ha => e.route.widen (rights i hi a ha),intact,
    idle,result.saved 7,result.saved 9,sameValue,
    ⟨result.stack.trans e.call.stack,result.fixed _ (by decide),result.fixed _ (by decide)⟩,
    result.pc,?_,agree,sys⟩
  have bytes : (Crypto.BlsFpMul.RISCV64.readLimbs out.mem (Crypto.BlsG1Compress.RISCV64.output u).base).bytes =
      Crypto.BlsG1Compress.reference (Crypto.BlsG1Compress.RISCV64.point u) := result.bytes
  have point : Crypto.BlsG1Compress.RISCV64.point u = readPoint u.mem (buffers s size).point.base := by
    rw [← e.args.point]
    exact Crypto.BlsSkToPk.RISCV64.point_read u
  rw [(compress_regions e.args).2,point] at bytes
  exact bytes

end Encoding
#print axioms Encoding.emit

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
