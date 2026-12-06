import Proofs.Ed25519ScalarReduce.RISCVSumValue
import Proofs.Ed25519ScalarReduce.RISCVPublic
import Proofs.Ed25519ScalarReduce.ARMScheduled

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 14000
set_option maxHeartbeats 6600000

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt blockAt_words words_decode modulusLimbs order_words)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.ModAdd (Words selectLimbs)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.ModMul (referenceValue)
open Crypto.P256.ModMul.RISCV64 (leftRegion rightRegion resultRegion constantRegion)
open EthLib.Base.ByteOrder (toLE)

def inputAt (cpu : CPU) :=
  blockAt cpu.mem (inputRegion cpu).base ++ blockAt cpu.mem ((inputRegion cpu).base + 32#64)

private theorem Invocation.kept_sum {base : Addr} (call : Invocation base) :
    readLimbs (finalEntry call.cpu).mem (stackSlot call.cpu 32).base =
      readLimbs (afterSum call.cpu).mem (stackSlot call.cpu 32).base := by
  rw [call.final_inputs.memory, one_memory_words]
  apply read_limbs_of_cells
  intro i
  let p := (stackSlot call.cpu 32).base + BitVec.ofNat 64 i.val
  have here : (stackSlot call.cpu 32).Contains p :=
    caller_region_contains_offset _ (call.slot_valid 32 (by decide)) i.val i.isLt
  have outside : ¬ (stackSlot call.cpu 64).Contains p :=
    fun hit => call.slot_apart 32 64 (by decide) (by decide) p ⟨here, hit⟩
  have ptr : (afterSum call.cpu).reg 2 + 32#64 = (stackSlot call.cpu 64).base := by
    rw [call.sum_run.stack]
    change (stackRegion call.cpu).base + 32#64 + 32#64 = (stackRegion call.cpu).base + 64#64
    bv_omega
  rw [ptr]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (call.slot_valid 64 (by decide)) p outside)

attribute [local irreducible] lowerEntry finalEntry afterFinal afterSum ScalarMul.RISCV64.reordered

theorem FinalRun.reduced {base : Addr} {call : Invocation base} {answer : Words}
    (run : FinalRun base call.cpu answer) :
    answer.value = reduceLimbs (lowInput call.cpu).value (highInput call.cpu).value := by
  obtain ⟨a,b,values,store,sum⟩ := call.sum_value
  let t := ScalarMul.RISCV64.reordered (finalEntry call.cpu)
  have g := call.final_footprint
  have stored : readLimbs (afterSum call.cpu).mem (stackSlot call.cpu 32).base = selectLimbs a b (modulusLimbs 0) := by
    rw [store]
    exact written_limbs _ _ _
  have left : readLimbs t.mem (leftRegion t).base = selectLimbs a b (modulusLimbs 0) := by
    rw [g.left, ScalarMul.RISCV64.reorder_memory]
    exact call.kept_sum.trans stored
  have right : readLimbs t.mem (rightRegion t).base = literalWords := by
    rw [g.right, ScalarMul.RISCV64.reorder_memory]
    have ptr : (localRegion call.cpu).base + 32#64 = (stackSlot call.cpu 64).base := by
      change (stackRegion call.cpu).base + 32#64 + 32#64 = (stackRegion call.cpu).base + 64#64
      bv_omega
    change readLimbs (finalEntry call.cpu).mem (stackSlot call.cpu 64).base = _
    rw [← ptr]
    exact call.literal_at_final
  have modulus : (readLimbs t.mem (constantRegion t).base).value = order := by
    rw [g.header, ScalarMul.RISCV64.reorder_memory]
    exact (congrArg Words.value (pool_words _ _ call.final_pool_word 0 (by decide))).trans order_words
  have reduced := product_value run.arithmetic call.final_regions modulus
  rw [left, right, sum, values.low, values.high] at reduced
  exact reduced

private theorem FinalRun.bytes {base : Addr} {call : Invocation base} {answer : Words}
    (run : FinalRun base call.cpu answer) :
    toLE 32 answer.value = reference (inputAt call.cpu) := by
  rw [run.reduced, inputAt, blockAt_words, blockAt_words, reference_append, words_decode, words_decode]
  rfl

private theorem Invocation.return_frame {base : Addr} (call : Invocation base) {answer}
    (body : FinalRun base call.cpu answer) (p : Addr)
    (stack : ¬ (stackRegion call.cpu).Contains p) (output : ¬ (outputRegion call.cpu).Contains p) :
    (returned call.cpu).mem.cells p = call.cpu.mem.cells p := by
  rw [call.return_run.memory]
  have g := call.final_footprint
  have noOutput : ¬ (resultRegion (ScalarMul.RISCV64.reordered (finalEntry call.cpu))).Contains p := by
    rw [g.result]
    exact output
  have noStack : ¬ (Crypto.P256.ModMul.RISCV64.stackRegion (ScalarMul.RISCV64.reordered (finalEntry call.cpu))).Contains p := by
    rw [g.stack]
    exact fun h => stack (regionSlice_inside _ 0 32 call.stack.valid (by change 32 ≤ 272; decide) p h)
  have frame := product_frame body.arithmetic call.final_regions p noOutput noStack
  rw [ScalarMul.RISCV64.reorder_memory] at frame
  have work : ¬ (workRegion call.cpu).Contains p :=
    fun h => stack (regionSlice_inside _ 0 160 call.stack.valid (by change 160 ≤ 272; decide) p h)
  exact frame.trans ((call.final_from_first p work).trans (call.lower_unchanged p stack))

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  bytes : blockAt out.mem (outputRegion call.cpu).base = reference (inputAt call.cpu)
  pc : out.pc = call.cpu.reg 1
  stack : out.reg 2 = call.cpu.reg 2
  callee : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  globalPointer : out.reg 3 = call.cpu.reg 3
  threadPointer : out.reg 4 = call.cpu.reg 4
  status : out.reg 10 = 0
  frame : ∀ p, (scopeAt base call.cpu).protected p → ¬ (outputRegion call.cpu).Contains p →
    ¬ (stackRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

theorem Invocation.result_from_agreement {base : Addr} (call : Invocation base) {out : CPU}
    (globals : (returned call.cpu).reg 3 = call.cpu.reg 3 ∧ (returned call.cpu).reg 4 = call.cpu.reg 4)
    (agree : BorrowAgreement (scopeAt base call.cpu).protected (returned call.cpu) out) : Result call out := by
  obtain ⟨answer, body⟩ := call.final_run
  have stored : readLimbs (afterFinal call.cpu).mem (outputRegion call.cpu).base = answer := by
    have result := product_stored body.arithmetic
    rwa [call.final_footprint.result] at result
  have ret := call.return_run
  have outputAgreement : readLimbs out.mem (outputRegion call.cpu).base =
      readLimbs (returned call.cpu).mem (outputRegion call.cpu).base := by
    apply read_limbs_of_cells
    intro i
    exact (agree.memory _ (.inr (.inr (caller_region_contains_offset _ call.outputValid i.val i.isLt)))).symm
  have actual : readLimbs out.mem (outputRegion call.cpu).base = answer := by
    rw [outputAgreement, ret.memory]
    exact stored
  have register (r : Reg) : out.reg r = (returned call.cpu).reg r := by
    unfold CPU.reg
    rw [agree.registers]
  refine ⟨?_, agree.pc.symm.trans ret.pc, (register 2).trans ret.stack, ?_, (register 3).trans globals.1,
    (register 4).trans globals.2, (register 10).trans ret.status, ?_⟩
  · rw [blockAt_words]
    change toLE 32 (readLimbs out.mem (outputRegion call.cpu).base).value = _
    rw [actual]
    exact body.bytes
  · intro i
    exact (register _).trans (ret.callee i)
  · intro p held output stack
    exact (agree.memory p held).symm.trans (call.return_frame body p stack output)

end Crypto.Ed25519.ScalarReduce.RISCV64
