import Proofs.KzgComputeCellsAndKzgProofs.ARMMove
import Proofs.KzgComputeCellsAndKzgProofs.ARMStable
import Proofs.KzgComputeCellsAndKzgProofs.ARMEnterSafety
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_readable schedule_writable)

variable {base : Word} {s u : State} {size : Nat}
    {c : Invocation rom base s size}

def opening (s : State) : Trace := decodedEvents (enterCode ++ [capacityBranch]) s

structure Entered (c : Invocation rom base s size) (env : Environment rom base s size) (u : State) : Prop where
  run : Step env 0 s (opening s) u
  idle : Idle c u
  same : OutputSame c u
  resume : Resume s s u
  site : u.pc = base + (if required ≤ size then 68#64 else 160#64)
  setup : u.readReg64 .x19 = s.readReg64 .x0
  input : u.readReg64 .x20 = s.readReg64 .x1
  work : u.readReg64 .x21 = s.readReg64 .x2
  output : u.readReg64 .x22 = s.readReg64 .x3
  proofs : u.readReg64 .x23 = s.readReg64 .x4

theorem Invocation.starting (c : Invocation rom base s size) (env : Environment rom base s size) :
    ∃ out, Entered c env out := by
  let u := runDecoded (enterCode ++ [capacityBranch]) s

  obtain ⟨out,path,proj,cells⟩ := move env 0 c.first c.first_access
  obtain ⟨pc,stack,live,regs⟩ := project proj
  obtain ⟨site,sp,ok,mem,setup,arg,work,dest,proofs⟩ := c.start
  have abi : Resume s s u := by
    unfold u
    rw [enter_effect _ c.saves c.read_size]
    exact ⟨rfl,c.live,rfl,rfl,rfl,rfl⟩
  have resume : Resume s s out :=
    ⟨stack.trans sp,live.trans ok,(congrArg Arm64.State.tpidrEl0 proj).symm.trans abi.thread,
     (congrArg Arm64.State.vregs proj).symm.trans abi.vectors,(congrArg Arm64.State.fpsr proj).symm.trans abi.fpsr,
     (regs _).trans abi.x18⟩
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      out.mem.cells p = (frameMem s 96).cells p := (cells p hit).symm.trans (congrArg (·.cells p) mem)
  refine ⟨out,path,⟨?_,fun p hit => schedule_readable path.path p hit (c.readable p hit),
    fun p hit => (schedule_writable path.path p (.inr hit)).trans (c.writable p hit)⟩,?_,resume,
    pc.trans site,(regs _).trans setup,(regs _).trans arg,(regs _).trans work,(regs _).trans dest,(regs _).trans proofs⟩

  · exact ⟨fun p hit => (eq p (.inl hit)).trans
      (c.outside (fun st => c.mapping.apart p hit (.inl st))),
      fun p hit => eq p (.inr (.inl (c.local_inside p (saves_inside c p hit))))⟩
  · exact fun p hit => (eq p (.inr (.inr (.inr hit)))).trans
      (c.outside (fun st => hit.elim (fun h => c.mapping.stackOutput p ⟨st,h⟩) (fun h => c.mapping.stackProof p ⟨st,h⟩)))

#print axioms Invocation.starting

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
