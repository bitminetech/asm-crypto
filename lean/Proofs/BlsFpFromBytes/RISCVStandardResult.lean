import Proofs.BlsFpFromBytes.RISCVStandardSchedule
import Reference.BlsFpFromBytes

namespace Crypto.BlsFpFromBytes.StandardRISCV64

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement)
open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (Op execute align_link)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpMul.RISCV64 (readLimbs writeLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult)
open Crypto.Kzg.FrMul.RISCV64 (save_outside)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)
open Crypto.BlsFpCanonical.RISCV64 (frameBase frameMemory savedReg)

abbrev encode (w : Words) := w.bytes

attribute [local irreducible] reference BlsFpFromBytes.status

def inputBytes {base : Addr} (c : Invocation base) :=
  (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes

def outputEffect {base : Addr} (c : Invocation base) (out : CPU) : Prop :=
  (∀ decoded, reference (inputBytes c) = some decoded →
    encode (readLimbs out.mem (outputRegion c.cpu).base) = decoded) ∧
  (reference (inputBytes c) = none →
    ∀ p, (outputRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p)

def Result {base : Addr} (c : Invocation base) (out : CPU) : Prop :=
  out.reg 10#5 = BlsFpFromBytes.status (inputBytes c) ∧
  outputEffect c out ∧
  out.pc = c.cpu.reg 1#5 ∧
  out.reg 2#5 = c.cpu.reg 2#5 ∧
  (∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)) ∧
  (∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r) ∧
  (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p)

theorem finished_effect {base : Addr} (c : Invocation base) (ready : CallReady c) (w : Words)
    (result : SerialResult (called c.cpu) (multiplied c.cpu) w) :
    Returned (multiplied c.cpu) (finished c.cpu) 0 := tail_effect _ _

attribute [local irreducible] called multiplied finished rejection

private theorem saved_area {base : Addr} (c : Invocation base) (ready : CallReady c) (off : Nat) (inside : off < 152) :
    let p := frameBase c.cpu + BitVec.ofNat 64 off
    ¬(Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Contains p ∧
      (stackRegion c.cpu).Contains p := by
  let p := frameBase c.cpu + BitVec.ofNat 64 off
  have included : (localRegion c.cpu).Contains p :=
    caller_region_contains_offset _ c.local_region.1 _ (by change off < 160; omega)
  have f : (frameBase c.cpu).toNat = (c.cpu.reg 2#5).toNat - 160 :=
    stack_sub 160 (by have := c.stackRoom; omega)
  have g : (stackRegion c.cpu).base.toNat = (c.cpu.reg 2#5).toNat - 240 := stack_sub 240 c.stackRoom
  have room := c.stackRoom
  have cap := (c.cpu.reg 2#5).isLt
  have val : p.toNat = (frameBase c.cpu).toNat + off := by
    unfold p
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, c.local_region.2 _ included⟩
  rw [ready.nested_stack]
  intro hit
  change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 80 at hit
  omega

private theorem saved_byte {base : Addr} (c : Invocation base) (ready : CallReady c) (w : Words)
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) w) (off : Nat) (above : 48 ≤ off) (fits : off < 152) :
    (multiplied c.cpu).mem.cells (frameBase c.cpu + BitVec.ofNat 64 off) =
      (frameMemory c.cpu).cells (frameBase c.cpu + BitVec.ofNat 64 off) := by
  have membership := saved_area c ready off fits
  have noResult : ¬(outputRegion c.cpu).Contains (frameBase c.cpu + BitVec.ofNat 64 off) :=
    fun out => c.stackOutput _ ⟨membership.2, out⟩
  have past := caller_outside_delta _ c.outputValid _ noResult
  have numerical : ((frameBase c.cpu + BitVec.ofNat 64 off) - frameBase c.cpu).toNat = off := by
    rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  rw [returned.memory, writeLimbs]
  have output : (called c.cpu).reg 12 = (outputRegion c.cpu).base := ready.dst
  rw [output, writeWords_outside _ _ _ _ _ past,
    save_outside _ (c.nested_region ready).1 _ membership.1, ready.memory,
    writeWords_outside _ _ _ _ _ (by omega)]

private theorem saved_word {base : Addr} (c : Invocation base) (ready : CallReady c) (w : Words)
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) w) (i : Fin 13) :
    (multiplied c.cpu).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) =
      c.cpu.reg (savedReg i) := by
  have agrees : (multiplied c.cpu).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) =
      (frameMemory c.cpu).read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact saved_byte c ready w returned _ (by omega) (by have := i.isLt; have := j.isLt; omega)
  exact agrees.trans (original_save c.cpu i)

private theorem result_words {base : Addr} (c : Invocation base) (ready : CallReady c) {out : CPU} {w : Words}
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) w)
    (same : BorrowAgreement (scope base c.cpu).protected (finished c.cpu) out) :
    readLimbs out.mem (outputRegion c.cpu).base = w := by
  have address : (called c.cpu).reg 12 = (outputRegion c.cpu).base := ready.dst
  have word (i : Fin 6) :
      out.mem.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = nthWord w i.val := by
    have held (j : Fin 8) : (scope base c.cpu).protected
      ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
      apply Or.inr
      apply Or.inl
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.outputValid _ (by
        change 8 * i.val + j.val < 48
        have := i.isLt
        have := j.isLt
        omega)
    rw [read64_eq_of_cells _ (fun j => (same.memory _ (held j)).symm), (finished_effect c ready _ returned).memory,
      returned.memory, address, writeLimbs]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have low := word 0
  have second := word 1
  have third := word 2
  have fourth := word 3
  have fifth := word 4
  have sixth := word 5
  simp [nthWord] at low second third fourth fifth sixth
  change Words.mk (out.mem.read64 (outputRegion c.cpu).base)
    (out.mem.read64 ((outputRegion c.cpu).base + 8#64))
    (out.mem.read64 ((outputRegion c.cpu).base + 16#64))
    (out.mem.read64 ((outputRegion c.cpu).base + 24#64))
    (out.mem.read64 ((outputRegion c.cpu).base + 32#64))
    (out.mem.read64 ((outputRegion c.cpu).base + 40#64)) = w
  rw [low, second, third, fourth, fifth, sixth]

private theorem preserved_fixed {base : Addr} {c : Invocation base} {a b d : List (List Crypto.RISCV64.Access)}
    (path : Path c a b d) (r : Reg) (member : r ∈ ([3#5, 4#5] : List Reg)) :
    (finished c.cpu).reg r = c.cpu.reg r := by
  have closure {ops : List Op} (tested : ops.all (fun i => !(i.target == some r)) = true) :
      ∀ i ∈ ops, i.target ≠ some r := by
    intro op h
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp tested op h
  have wrapper : ∀ r ∈ ([3#5, 4#5] : List Reg), transfer.all (fun i => !(i.target == some r)) = true := by decide +kernel
  have child : ∀ r ∈ ([3#5, 4#5] : List Reg), Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.all
      (fun i => !(i.target == some r)) = true := by decide +kernel
  have tail : ∀ r ∈ ([3#5, 4#5] : List Reg), (tail 0).all (fun i => !(i.target == some r)) = true := by decide +kernel
  exact (path.tail.keeps_register r (closure (tail r member))).trans
    ((path.inner.keeps_register r (closure (child r member))).trans
      (path.wrapper.keeps_register r (closure (wrapper r member))))


theorem accept_result {base : Addr} (c : Invocation base) (valid : c.valid) (ready : CallReady c)
    {out : CPU} {w : Words} {a b d : List (List Crypto.RISCV64.Access)} (path : Path c a b d)
    (body : SerialResult (called c.cpu) (multiplied c.cpu) w)
    (same : BorrowAgreement (scope base c.cpu).protected (finished c.cpu) out) : Result c out := by
  have frame := finished_effect c ready w body
  have outReg (r : Reg) : out.reg r = (finished c.cpu).reg r := by simp only [CPU.reg, same.registers]
  have stack : (multiplied c.cpu).reg 2#5 = frameBase c.cpu := body.stack.trans ready.sp
  have ret : (finished c.cpu).pc = c.cpu.reg 1#5 := by
    rw [frame.pc, stack]
    have saved : (multiplied c.cpu).mem.read64 (frameBase c.cpu + 48#64) = c.cpu.reg 1#5 :=
      saved_word c ready w body 0
    rw [saved]
    exact align_link _ c.returnAlign
  have restore : (finished c.cpu).reg 2#5 = c.cpu.reg 2#5 := by
    rw [frame.stack, stack, frameBase]
    exact BitVec.sub_add_cancel _ _
  have saved (i : Fin 13) : (finished c.cpu).reg (savedReg i) = c.cpu.reg (savedReg i) := by
    rw [frame.saved, stack]
    exact saved_word c ready w body i
  have output := (congrArg encode (result_words c ready body same)).trans (ready.serial_value w body)
  refine ⟨(outReg 10#5).trans (frame.status.trans (status_valid (inputBytes c) valid).symm), ?_,
    same.pc.symm.trans ret, (outReg _).trans restore, fun i => (outReg _).trans (saved i),
    fun r hit => (outReg r).trans (preserved_fixed path r hit), ?_⟩
  · have expected := reference_valid (inputBytes c) valid
    constructor
    · intro decoded matched
      exact output.trans (Option.some.inj (expected.symm.trans matched))
    · intro none
      cases congrArg Option.isSome (expected.symm.trans none)
  · intro p held outside
    have noStack : ¬(stackRegion c.cpu).Contains p := fun h => outside (.inr h)
    have noOutput : ¬(outputRegion c.cpu).Contains p := fun h => outside (.inl h)
    have noChild : ¬(Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Contains p :=
      fun h => noStack ((c.nested_region ready).2 p h)
    have addr : (called c.cpu).reg 12 = (outputRegion c.cpu).base := ready.dst
    refine (same.memory p held).symm.trans ?_
    rw [frame.memory, body.memory, addr, writeLimbs, writeWords_outside _ _ _ _ _
      (caller_outside_delta _ c.outputValid _ noOutput), save_outside _ (c.nested_region ready).1 _ noChild]
    exact ready.outside p noStack

theorem reject_result {base : Addr} (c : Invocation base) (invalid : ¬c.valid)
    {out : CPU} {events : List (List Crypto.RISCV64.Access)}
    (path : Crypto.Poly1305.RISCV64.Replay riscvInstructions base c.cpu rejectProgram events (rejection c.cpu))
    (same : BorrowAgreement (scope base c.cpu).protected (rejection c.cpu) out) : Result c out := by
  have frame := reject_effect c
  have outReg (r : Reg) : out.reg r = (rejection c.cpu).reg r := by simp only [CPU.reg, same.registers]
  have follows : ∀ r ∈ ([3#5, 4#5] : List Reg), rejectProgram.all (fun i => !(i.target == some r)) = true := by
    decide +kernel
  refine ⟨(outReg _).trans (frame.status.trans (status_invalid (inputBytes c) (Nat.not_lt.mp invalid)).symm), ?_,
    same.pc.symm.trans frame.pc, (outReg _).trans frame.stack,
    fun i => (outReg _).trans (frame.saved i), ?_, ?_⟩
  · have expected := reference_invalid (inputBytes c) (Nat.not_lt.mp invalid)
    constructor
    · intro decoded matched
      cases congrArg Option.isSome (expected.symm.trans matched)
    · intro _
      exact scheduled_reject_no_output_write c out same
  · intro r relevant
    apply (outReg r).trans
    apply path.keeps_register
    intro op member
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp (follows r relevant) op member
  · intro p held outside
    refine (same.memory p held).symm.trans ?_
    rw [frame.memory]
    exact frame_keeps c p (fun inside => outside (.inr inside))

end Crypto.BlsFpFromBytes.StandardRISCV64
