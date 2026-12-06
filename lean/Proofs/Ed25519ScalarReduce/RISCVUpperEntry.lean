import Proofs.Ed25519ScalarReduce.RISCVLowerSail

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.ModMul.RISCV64 (saveRegs restore_saved saved_words)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs)

def beforeUpper (s : CPU) := execute mulUpperArgs (afterLower s)
def upperEntry (s : CPU) := CallSite.upperProduct.op.step (beforeUpper s)

structure UpperInputs (base : Addr) (s : CPU) : Prop where
  pc : (upperEntry s).pc = base + mulDelta
  returnLink : (upperEntry s).reg 1 = base + 114#64
  stack : (upperEntry s).reg 2 = (localRegion s).base
  left : (upperEntry s).reg 10 = (localRegion s).base + 32#64
  right : (upperEntry s).reg 11 = (poolRegion base).base + 104#64
  table : (upperEntry s).reg 12 = (poolRegion base).base
  result : (upperEntry s).reg 13 = (localRegion s).base + 96#64
  output : (upperEntry s).reg 8 = s.reg 11
  pool : (upperEntry s).reg 9 = (poolRegion base).base
  memory : (upperEntry s).mem = (afterLower s).mem

private theorem upper_arguments_cursor (s : CPU) : (execute mulUpperArgs s).pc = s.pc + 10#64 := by
  simp (config := {decide := true}) [mulUpperArgs, move, addr, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, BitVec.add_assoc]

attribute [local irreducible] afterLower lowerEntry

theorem LowerRun.restores_pointers {base : Addr} {call : Invocation base} {answer}
    (lower : LowerRun base call.cpu answer) :
    (afterLower call.cpu).reg 8 = call.cpu.reg 11 ∧ (afterLower call.cpu).reg 9 = (poolRegion base).base := by
  let s := lowerEntry call.cpu
  let t := ScalarMul.RISCV64.reordered s
  have r8 : t.reg 8 = s.reg 8 := by rw [ScalarMul.RISCV64.reorder_effect]; rfl
  have r9 : t.reg 9 = s.reg 9 := by rw [ScalarMul.RISCV64.reorder_effect]; rfl
  have saved8 := restore_saved t (afterLower call.cpu) answer call.lower_regions lower.arithmetic (8, 0) (by decide)
  have saved9 := restore_saved t (afterLower call.cpu) answer call.lower_regions lower.arithmetic (9, 1) (by decide)
  exact ⟨saved8.trans (r8.trans call.lower_inputs.output), saved9.trans (r9.trans call.lower_inputs.pool)⟩

theorem LowerRun.upper_inputs {base : Addr} {call : Invocation base} {answer} (lower : LowerRun base call.cpu answer) :
    UpperInputs base call.cpu := by
  let s := afterLower call.cpu
  let pre := beforeUpper call.cpu
  have pc : pre.pc = base + BitVec.ofNat 64 CallSite.upperProduct.offset := by
    have cursor : pre.pc = s.pc + 10#64 := upper_arguments_cursor s
    rw [cursor, lower.cursor]
    change base + 100#64 + 10#64 = base + 110#64
    bv_omega
  obtain ⟨target, _, memory, kept⟩ := CallSite.upperProduct.retirement base pre pc
  have fields := mulUpper_arguments s
  have pointers := lower.restores_pointers (call := call)
  have link : (upperEntry call.cpu).reg 1 = base + 114#64 := CallSite.upperProduct.resume base pre pc
  exact ⟨target, link, (kept 2 (by decide)).trans (fields.stack.trans lower.stack),
    (kept 10 (by decide)).trans (fields.first.trans (congrArg (· + 32#64) lower.stack)),
    (kept 11 (by decide)).trans (fields.second.trans (congrArg (· + 104#64) pointers.2)),
    (kept 12 (by decide)).trans (fields.third.trans pointers.2),
    (kept 13 (by decide)).trans (fields.fourth.trans (congrArg (· + 96#64) lower.stack)),
    (kept 8 (by decide)).trans (fields.resultPointer.trans pointers.1),
    (kept 9 (by decide)).trans (fields.modulusPointer.trans pointers.2), memory.trans fields.memory⟩

theorem Invocation.upper_inputs {base : Addr} (call : Invocation base) : UpperInputs base call.cpu := by
  obtain ⟨_, lower⟩ := call.lower_run
  exact lower.upper_inputs (call := call)

theorem LowerRun.preserves_cell {base : Addr} {call : Invocation base} {answer}
    (lower : LowerRun base call.cpu answer) (p : Addr)
    (frame : ¬ (Crypto.P256.ModMul.RISCV64.stackRegion (ScalarMul.RISCV64.reordered (lowerEntry call.cpu))).Contains p)
    (result : ¬ (Crypto.P256.ModMul.RISCV64.resultRegion (ScalarMul.RISCV64.reordered (lowerEntry call.cpu))).Contains p) :
    (afterLower call.cpu).mem.cells p = (lowerEntry call.cpu).mem.cells p := by
  let child := ScalarMul.RISCV64.reordered (lowerEntry call.cpu)
  have geometry := call.lower_regions
  have resultGap := caller_outside_delta _ geometry.result p result
  have stackGap := caller_outside_delta _ geometry.stack p frame
  rw [lower.arithmetic.memory, writeLimbs]
  refine (writeWords_outside _ _ _ _ _ resultGap).trans ?_
  rw [saved_words]
  exact (writeWords_outside _ _ _ _ _ stackGap).trans (by rw [ScalarMul.RISCV64.reorder_memory])

end Crypto.Ed25519.ScalarReduce.RISCV64
