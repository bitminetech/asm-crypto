import Proofs.BlsG2Mul.ARMDoubleView
import Proofs.BlsG2Mul.ARMLinked
import Proofs.BlsG2Mul.Memory
import Proofs.BlsG2Add.ARMOriginal
import Proofs.BlsG2Add.ARMCallFacts
import Proofs.BlsG2Add.ARMCallTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State Memory)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointValue pointRegion readPoint)
open Crypto.BlsG2Add.ARM64 (readFp2_restricted)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_pc view_live restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)
open Crypto.Baseline (BorrowScope)

structure Resumed (s out : State) : Prop where
  returned : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  live : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  platform : Crypto.AES128CTR.ARM64.RegisterFrame BlsG2Add.ARM64.keepPlatform s out
  result : out.readReg64 .x19 = s.readReg64 .x19
  point : out.readReg64 .x20 = s.readReg64 .x20
  index : out.readReg64 .x21 = s.readReg64 .x21
  scalar : out.readReg64 .x22 = s.readReg64 .x22

theorem point_view (sc : BorrowScope) (m : Memory) (p : Word) :
    pointValue (restrictMem sc m) p = pointValue m p := by
  simp only [pointValue,readFp2_restricted]

theorem read_view (sc : BorrowScope) (m : Memory) (p : Word) :
    readPoint (restrictMem sc m) p = readPoint m p := by
  simp only [readPoint,readFp2_restricted]

def doubleRoute {base : Word} (c : BlsG2Double.ARM64.Resources (doubleBase base)) (events : List InstructionObservation) : Prop :=
  ∃ small, BlsG2Double.ARM64.Transcript (doubleBase base) (DoubleView.clipped c).cpu small events

theorem double_path {base : Word} (c : BlsG2Double.ARM64.Resources (doubleBase base))
    (aligned : (doubleBase base).toNat % 4 = 0) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ doubleRoute (base := base) c events ∧
      Resumed c.cpu out ∧ pointValue out.mem (c.cpu.readReg64 .x1) =
        BlsG2Double.reference (readPoint c.cpu.mem (c.cpu.readReg64 .x0)) ∧
      ∀ p, ¬(BlsG2Double.ARM64.scopeAt (doubleBase base) c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p := by
  let sc := BlsG2Double.ARM64.scopeAt (doubleBase base) c.cpu
  let child := DoubleView.clipped c
  obtain ⟨small,events,path,route,result⟩ := BlsG2Double.ARM64.serial child aligned
  obtain ⟨actual,walk,viewOut,frame⟩ :=
    restore_linked_path (scope := sc) (lift_double (base := base) path) c.cpu (by rfl)
  have caller := result.caller
  have value := result.value
  have keep := BlsG2Double.ARM64.transcript_frame route
  rw [viewOut] at caller keep value
  refine ⟨actual,events,walk,⟨small,route⟩,?_,?_,frame⟩
  · exact ⟨caller.returns,caller.stack,caller.live,caller.status,
      ⟨fun i hi => keep.regs i (by simp [BlsG2Double.ARM64.protectedRegister,beq_iff_eq.mp hi]),
        keep.vectors,keep.fpsr,keep.threadPointer⟩,
      caller.saved 2,caller.saved 3,keep.regs 21#5 (by decide),keep.regs 22#5 (by decide)⟩
  · change pointValue (restrictMem sc actual.mem) (c.cpu.readReg64 .x1) =
      BlsG2Double.reference (readPoint (restrictMem sc c.cpu.mem) (c.cpu.readReg64 .x0)) at value
    simpa only [point_view,read_view] using value

theorem double_count {base : Word} {c : BlsG2Double.ARM64.Resources (doubleBase base)}
    {e : List InstructionObservation} (h : doubleRoute (base := base) c e) :
    e.length = BlsG2Double.ARM64.stepsBound := by
  obtain ⟨_,t⟩ := h
  exact BlsG2Double.ARM64.transcript_count t

theorem double_public {base : Word} {c d : BlsG2Double.ARM64.Resources (doubleBase base)}
    {e f : List InstructionObservation} (h : doubleRoute (base := base) c e)
    (j : doubleRoute (base := base) d f) (same : BlsG2Double.ARM64.SamePublic c.cpu d.cpu) : e = f := by
  obtain ⟨_,t⟩ := h
  obtain ⟨_,u⟩ := j
  exact BlsG2Double.ARM64.transcript_public (DoubleView.clipped c) (DoubleView.clipped d)
    ⟨same.src,same.dst,same.stack,same.link⟩ t u

#print axioms double_path
#print axioms double_count
#print axioms double_public

def addRoute {base : Word} (c : BlsG2Add.ARM64.Resources (addBase base)) (events : List InstructionObservation) : Prop :=
  ∃ small, BlsG2Add.ARM64.CallRoute (BlsG2Add.ARM64.clipped c) small events

theorem add_path {base : Word} (c : BlsG2Add.ARM64.Resources (addBase base))
    (aligned : (addBase base).toNat % 4 = 0) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ addRoute (base := base) c events ∧
      Resumed c.cpu out ∧ pointValue out.mem (c.cpu.readReg64 .x2) =
        BlsG2Add.reference (readPoint c.cpu.mem (c.cpu.readReg64 .x0)) (readPoint c.cpu.mem (c.cpu.readReg64 .x1)) ∧
      ∀ p, ¬(BlsG2Add.ARM64.scopeAt (addBase base) c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p := by
  let sc := BlsG2Add.ARM64.scopeAt (addBase base) c.cpu
  let child := BlsG2Add.ARM64.clipped c
  obtain ⟨small,events,path,route,result⟩ := BlsG2Add.ARM64.native_call child aligned
  obtain ⟨actual,walk,viewOut,frame⟩ :=
    restore_linked_path (scope := sc) (lift_add (base := base) path) c.cpu (by rfl)
  have caller := result.caller
  have value := result.value
  have keep := BlsG2Add.ARM64.call_platform route
  rw [viewOut] at caller keep value
  refine ⟨actual,events,walk,⟨small,route⟩,?_,?_,frame⟩
  · have status := result.status
    rw [viewOut] at status
    exact ⟨caller.returns,caller.stack,caller.live,status,⟨keep.regs,keep.vectors,keep.fpsr,keep.threadPointer⟩,
      caller.saved 2,caller.saved 3,caller.saved 4,caller.saved 5⟩
  · change pointValue (restrictMem sc actual.mem) (c.cpu.readReg64 .x2) =
      BlsG2Add.reference (readPoint (restrictMem sc c.cpu.mem) (c.cpu.readReg64 .x0)) (readPoint (restrictMem sc c.cpu.mem) (c.cpu.readReg64 .x1)) at value
    simpa only [point_view,read_view] using value

theorem add_count {base : Word} {c : BlsG2Add.ARM64.Resources (addBase base)}
    {e : List InstructionObservation} (h : addRoute (base := base) c e) :
    e.length = BlsG2Add.ARM64.stepsBound := by
  obtain ⟨_,t⟩ := h
  exact BlsG2Add.ARM64.call_count t

theorem add_public {base : Word} {c d : BlsG2Add.ARM64.Resources (addBase base)}
    {e f : List InstructionObservation} (h : addRoute (base := base) c e)
    (j : addRoute (base := base) d f) (same : BlsG2Add.ARM64.SamePublic c.cpu d.cpu) : e = f := by
  obtain ⟨_,t⟩ := h
  obtain ⟨_,u⟩ := j
  exact BlsG2Add.ARM64.call_events (BlsG2Add.ARM64.clipped c) (BlsG2Add.ARM64.clipped d)
    ⟨same.first,same.second,same.destination,same.stack,same.link⟩ t u

#print axioms add_path
#print axioms add_count
#print axioms add_public

end Crypto.BlsG2Mul.ARM64
