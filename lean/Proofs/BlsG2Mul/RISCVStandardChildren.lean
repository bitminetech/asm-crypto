import Proofs.BlsG2Mul.RISCVStandardFamily
import Proofs.BlsG2Mul.Memory
import Proofs.BlsG2Add.RISCVCount
import Proofs.BlsG2Add.RISCVTrace
import Proofs.BlsG2Double.RISCVTrace

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 4800000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (Addr CPU Access Memory)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_read64)
open Crypto.BlsG2Double (readPoint pointValue)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

abbrev Trace := List (List Access)

structure Resumed (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  sp : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem read_view (sc : BorrowScope) (m : Memory) (p : Addr) :
    readPoint (restrictMem sc m) p = readPoint m p := by
  simp only [readPoint,readFp2,readWords,restricted_read64]

theorem point_view (sc : BorrowScope) (m : Memory) (p : Addr) :
    pointValue (restrictMem sc m) p = pointValue m p := by
  simp only [pointValue,readFp2,readWords,restricted_read64]

def doubleRoute {entry : CPU} (c : BlsG2Double.RISCV64.Caller (doubleBase entry.pc)) (events : Trace) : Prop :=
  ∃ small, BlsG2Double.RISCV64.Transcript (BlsG2Double.RISCV64.clip c) small events

theorem double_path {entry : CPU} (c : BlsG2Double.RISCV64.Caller (doubleBase entry.pc)) :
    ∃ out e, Replay (linkedAt entry) c.cpu e out ∧ doubleRoute (entry := entry) c e ∧
      Resumed c.cpu out ∧ pointValue out.mem (c.cpu.reg 11#5) =
        BlsG2Double.reference (readPoint c.cpu.mem (c.cpu.reg 10#5)) ∧
      ∀ p, ¬(BlsG2Double.RISCV64.scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p := by
  let sc := BlsG2Double.RISCV64.scopeAt c.cpu
  let child := BlsG2Double.RISCV64.clip c
  obtain ⟨t,e,path,route,result⟩ := BlsG2Double.RISCV64.serial child
  obtain ⟨out,original,small,frame⟩ := BlsG2Double.RISCV64.Path.restore (scope := sc) (actual := c.cpu) path rfl
  have call := result.caller
  have value := result.value
  rw [small] at call value
  refine ⟨out,e,embed_double (entry := entry) (childStart := child.cpu) c.pc original,⟨t,route⟩,
    ⟨call.pc,call.sp,call.saved⟩,?_,frame⟩
  change pointValue (restrictMem sc out.mem) (c.cpu.reg 11#5) =
    BlsG2Double.reference (readPoint (restrictMem sc c.cpu.mem) (c.cpu.reg 10#5)) at value
  simpa only [point_view,read_view] using value

theorem double_count {entry : CPU} {c : BlsG2Double.RISCV64.Caller (doubleBase entry.pc)}
    {e : Trace} (a : doubleRoute (entry := entry) c e) : e.length = BlsG2Double.RISCV64.traceBound := by
  obtain ⟨_,route⟩ := a
  exact BlsG2Double.RISCV64.transcript_count route

theorem double_public {entry other : CPU} {c : BlsG2Double.RISCV64.Caller (doubleBase entry.pc)}
    {d : BlsG2Double.RISCV64.Caller (doubleBase other.pc)} {e f : Trace}
    (a : doubleRoute (entry := entry) c e) (b : doubleRoute (entry := other) d f)
    (base : entry.pc = other.pc) (same : BlsG2Double.RISCV64.SamePublic c.cpu d.cpu) : e = f := by
  obtain ⟨_,left⟩ := a
  obtain ⟨_,right⟩ := b
  cases entry; cases other; simp only at base; cases base
  exact BlsG2Double.RISCV64.transcript_public (BlsG2Double.RISCV64.clip c) (BlsG2Double.RISCV64.clip d)
    ⟨same.pc,same.sp,same.input,same.result,same.link⟩ left right

#print axioms double_path
#print axioms double_count
#print axioms double_public

def addRoute {entry : CPU} (c : BlsG2Add.RISCV64.Caller (addBase entry.pc)) (events : Trace) : Prop :=
  ∃ small, BlsG2Add.RISCV64.CallRoute (BlsG2Add.RISCV64.clip c) small events

theorem add_path {entry : CPU} (c : BlsG2Add.RISCV64.Caller (addBase entry.pc)) :
    ∃ out e, Replay (linkedAt entry) c.cpu e out ∧ addRoute (entry := entry) c e ∧
      Resumed c.cpu out ∧ pointValue out.mem (c.cpu.reg 12#5) =
        BlsG2Add.reference (readPoint c.cpu.mem (c.cpu.reg 10#5)) (readPoint c.cpu.mem (c.cpu.reg 11#5)) ∧
      ∀ p, ¬(BlsG2Add.RISCV64.scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p := by
  let sc := BlsG2Add.RISCV64.scopeAt c.cpu
  let child := BlsG2Add.RISCV64.clip c
  obtain ⟨t,e,path,route,result⟩ := BlsG2Add.RISCV64.native_call child
  obtain ⟨out,original,small,frame⟩ := BlsG2Add.RISCV64.Path.restore (scope := sc) (actual := c.cpu) path rfl
  have call := result.caller
  have value := result.value
  rw [small] at call value
  refine ⟨out,e,embed_add (entry := entry) (childStart := child.cpu) c.pc original,⟨t,route⟩,
    ⟨call.pc,call.sp,call.saved⟩,?_,frame⟩
  change pointValue (restrictMem sc out.mem) (c.cpu.reg 12#5) =
    BlsG2Add.reference (readPoint (restrictMem sc c.cpu.mem) (c.cpu.reg 10#5)) (readPoint (restrictMem sc c.cpu.mem) (c.cpu.reg 11#5)) at value
  simpa only [point_view,read_view] using value

theorem add_count {entry : CPU} {c : BlsG2Add.RISCV64.Caller (addBase entry.pc)}
    {e : Trace} (a : addRoute (entry := entry) c e) : e.length = BlsG2Add.RISCV64.traceBound := by
  obtain ⟨_,route⟩ := a
  exact BlsG2Add.RISCV64.route_count route

theorem add_public {entry other : CPU} {c : BlsG2Add.RISCV64.Caller (addBase entry.pc)}
    {d : BlsG2Add.RISCV64.Caller (addBase other.pc)} {e f : Trace}
    (a : addRoute (entry := entry) c e) (b : addRoute (entry := other) d f)
    (base : entry.pc = other.pc) (same : BlsG2Add.RISCV64.SamePublic c.cpu d.cpu) : e = f := by
  obtain ⟨_,left⟩ := a
  obtain ⟨_,right⟩ := b
  cases entry; cases other; simp only at base; cases base
  exact BlsG2Add.RISCV64.call_public (BlsG2Add.RISCV64.clip c) (BlsG2Add.RISCV64.clip d)
    ⟨same.pc,same.sp,same.first,same.second,same.output,same.link⟩ left right

#print axioms add_path
#print axioms add_count
#print axioms add_public

end Crypto.BlsG2Mul.Standard.RISCV64
