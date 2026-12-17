import Proofs.KzgComputeKzgProof.X86Pair
import Proofs.KzgComputeKzgProof.X86EncodeEnv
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


structure WriteRun (e : Writing c u) (env : Environment c) (tick : Nat)
     (es : Trace) (v : Cpu) : Prop where
  run : Crypto.Kzg.FrToBytes.X86_64.PointRun e.caller (e.context env tick) es v
  allowed : Allowed rom profile base s size es
  idle : Idle c v
  resume : Resume s u v
  pc : v.rip = u.mem.readSize .q (u.regs.get .rsp)
  keeps : ∀ p, (scope rom profile base s size).protected p → ¬(Crypto.Kzg.FrToBytes.X86_64.scope (encodeBase base) u).exclusive p → v.mem.read p = u.mem.read p

theorem encode_adapt (e : Writing c u) (env : Environment c) (tick : Nat)
    {es : Trace}
    (run : Crypto.Kzg.FrToBytes.X86_64.PointRun e.caller (e.context env tick) es v) :
    WriteRun e env tick es v := by
  have result := run.result
  have path := run.path
  have rights := run.allowed
  have keep : ∀ p, (scope rom profile base s size).protected p → ¬(Crypto.Kzg.FrToBytes.X86_64.scope (encodeBase base) u).exclusive p → v.mem.read p = u.mem.read p := by
    intro p hit off
    apply Crypto.Kzg.ComputeCells.X86_64.linked_keeps path (Crypto.Kzg.ComputeCells.X86_64.nested_holds env tick e.route hit)
    exact fun i hi w => off ((rights i hi).2.1 p w)
  have idle : Idle c v := by
    exact ⟨e.intact keep⟩
  refine ⟨run,fun i hi => e.route.widen (rights i hi),idle,?_,result.pc,keep⟩
  have stack : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    have st : v.regs.get .rsp = u.regs.get .rsp + 8#64 := result.stack
    rw [st,e.call.stack,localStack]
    bv_kernel
  exact ⟨stack,result.live,(congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) result.platform)⟩

#print axioms encode_adapt

end Crypto.Kzg.ComputeKzgProof.X86_64
