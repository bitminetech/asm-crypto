import Proofs.BlsFpCanonical.RISCVStandardFixedRegisters
import Proofs.BlsFpCanonical.RISCVStandardSchedule
import Proofs.BlsFpCanonical.WordReference

namespace Crypto.BlsFpCanonical.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (Op execute align_link)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpMul.RISCV64 (readLimbs writeLimbs)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult)
open Crypto.Kzg.FrMul.RISCV64 (save_outside)
open EthLib.Base.ByteOrder (ofLE toLE)

abbrev encode (w : Words) := w.bytes

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  bytes : encode (readLimbs out.mem (outputRegion c.cpu).base) =
    referenceBytes (encode (readLimbs c.cpu.mem (inputRegion c.cpu).base))
  statusCode : out.reg 10#5 = 0
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  calleeSaved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem saved_area {base : Addr} (c : Invocation base) (off : Nat) (inside : off < 152) :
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
  rw [(prepared c).nested_stack]
  intro hit
  change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 80 at hit
  omega

private theorem saved_byte {base : Addr} (c : Invocation base) (w : Words)
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) w) (off : Nat) (above : 48 ≤ off) (fits : off < 152) :
    (multiplied c.cpu).mem.cells (frameBase c.cpu + BitVec.ofNat 64 off) =
      (frameMemory c.cpu).cells (frameBase c.cpu + BitVec.ofNat 64 off) := by
  have membership := saved_area c off fits
  have noResult : ¬(outputRegion c.cpu).Contains (frameBase c.cpu + BitVec.ofNat 64 off) :=
    fun out => c.stackOutput _ ⟨membership.2, out⟩
  have past := caller_outside_delta _ c.outputValid _ noResult
  have numerical : ((frameBase c.cpu + BitVec.ofNat 64 off) - frameBase c.cpu).toNat = off := by
    rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  rw [returned.memory, writeLimbs]
  have output : (called c.cpu).reg 12 = (outputRegion c.cpu).base := (prepared c).output
  rw [output, writeWords_outside _ _ _ _ _ past,
    save_outside _ c.nested_region.1 _ membership.1, (prepared c).memory,
    writeWords_outside _ _ _ _ _ (by omega)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem saved_word {base : Addr} (c : Invocation base) (w : Words)
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) w) (i : Fin 13) :
    (multiplied c.cpu).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) =
      c.cpu.reg (savedReg i) := by
  have agrees : (multiplied c.cpu).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) =
      (frameMemory c.cpu).read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact saved_byte c w returned (48 + 8 * i.val + j.val) (by omega) (by have := i.isLt; have := j.isLt; omega)
  rw [agrees, frame_words, BitVec.ofNat_add, ← BitVec.add_assoc, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  change (reserve c.cpu).reg (savedReg i) = c.cpu.reg (savedReg i)
  unfold reserve
  change (c.cpu.put 2#5 (frameBase c.cpu)).reg (savedReg i) = _
  have nonzero : savedReg i ≠ (0 : Reg) := (show ∀ j : Fin 13, savedReg j ≠ 0#5 by decide +kernel) i
  rw [Crypto.RISCV64.reg_put, if_neg nonzero, if_neg (frame_held c.cpu i).2]

theorem Invocation.saved {base : Addr} (c : Invocation base) (w : Words)
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) w) (i : Fin 13) :
    (finished c.cpu).reg (savedReg i) = c.cpu.reg (savedReg i) := by
  change (execute epilogue (multiplied c.cpu)).reg (savedReg i) = _
  have stack : (multiplied c.cpu).reg 2#5 = frameBase c.cpu := returned.stack.trans (prepared c).sp
  rw [frame_exit, saved_register_restored, stack]
  exact saved_word c w returned i

theorem Invocation.return_pc {base : Addr} (c : Invocation base) (w : Words)
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) w) :
    (finished c.cpu).pc = c.cpu.reg 1#5 := by
  have stack : (multiplied c.cpu).reg 2#5 = frameBase c.cpu := returned.stack.trans (prepared c).sp
  change (execute epilogue (multiplied c.cpu)).pc = _
  rw [frame_exit]
  change ((multiplied c.cpu).mem.read64 ((multiplied c.cpu).reg 2#5 + 48#64) &&& (-2#64)) = _
  rw [stack]
  have link : (multiplied c.cpu).mem.read64 (frameBase c.cpu + 48#64) = c.cpu.reg 1#5 :=
    saved_word c w returned 0
  rw [link]
  exact align_link _ c.returnAlign

attribute [local irreducible] called multiplied

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem serial_value {base : Addr} (c : Invocation base) (out : Words)
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) out) :
    encode out = referenceBytes (encode (readLimbs c.cpu.mem (inputRegion c.cpu).base)) := by
  let prep := prepared c
  have preserved := c.preserved_limbs (inputRegion c.cpu) (by change 48 ≤ 48; decide) c.inputValid c.stackInput
  have left : (called c.cpu).reg 10 = (inputRegion c.cpu).base := prep.left
  have right : (called c.cpu).reg 11 = frameBase c.cpu := prep.right
  have operand : readLimbs (Crypto.Kzg.FrMul.RISCV64.savedMemory (called c.cpu)) (frameBase c.cpu) =
      (⟨1#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩ : Words) := by
    have slots := literal_region c
    have keep := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside _ c.nested_region.1
      (⟨frameBase c.cpu, 48⟩ : Region) slots.1 slots.2 (by change 48 ≤ 48; decide)
    exact keep.trans prep.literal_words
  have source : (readLimbs (Crypto.Kzg.FrMul.RISCV64.savedMemory (called c.cpu)) ((called c.cpu).reg 10)).value =
      (readLimbs c.cpu.mem (inputRegion c.cpu).base).value := by
    rw [left]
    exact congrArg Words.value preserved
  have unit : (readLimbs (Crypto.Kzg.FrMul.RISCV64.savedMemory (called c.cpu)) ((called c.cpu).reg 11)).value = one.value := by
    rw [right]
    exact congrArg Words.value operand
  exact words_reference _ _ c.inputCanonical
    (returned.refer.trans (congrArg₂ Crypto.BlsFpMul.referenceValue source unit))

attribute [local irreducible] finished

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem result_words {base : Addr} (c : Invocation base) {out : CPU} {w : Words}
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) w)
    (same : BorrowAgreement (scope base c.cpu).protected (finished c.cpu) out) :
    readLimbs out.mem (outputRegion c.cpu).base = w := by
  have address : (called c.cpu).reg 12 = (outputRegion c.cpu).base := (prepared c).output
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
    let p := (outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)
    have actual : out.mem.read64 p = (finished c.cpu).mem.read64 p :=
      read64_eq_of_cells p (fun j => (same.memory _ (held j)).symm)
    rw [show out.mem.read64 _ = _ from actual, c.finished_memory, returned.memory, address, writeLimbs]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have low := word 0
  have second := word 1
  have third := word 2
  have high := word 3
  have fifth := word 4
  have sixth := word 5
  cases w
  simp [readLimbs, nthWord] at low second third high fifth sixth ⊢
  exact ⟨low, second, third, high, fifth, sixth⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem preserved_fixed {base : Addr} {c : Invocation base} {a b d : List (List Crypto.RISCV64.Access)}
    (path : Path c a b d) (r : Reg) (member : r ∈ ([3#5, 4#5] : List Reg)) :
    (finished c.cpu).reg r = c.cpu.reg r := by
  have closure {ops : List Op} (tested : ops.all (fun i => !(i.target == some r)) = true) :
      ∀ i ∈ ops, i.target ≠ some r := by
    intro op h
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp tested op h
  have wrapper : ∀ r ∈ ([3#5, 4#5] : List Reg), transfer.all (fun i => !(i.target == some r)) = true := by decide +kernel
  have tail : ∀ r ∈ ([3#5, 4#5] : List Reg), afterCall.all (fun i => !(i.target == some r)) = true := by decide +kernel
  exact (path.tail.keeps_register r (closure (tail r member))).trans
    ((path.inner.keeps_register r (closure (child_keeps_fixed r member))).trans
      (path.wrapper.keeps_register r (closure (wrapper r member))))

theorem outside_writes {base : Addr} (c : Invocation base) {w : Words}
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) w) (p : Addr)
    (noOutput : ¬(outputRegion c.cpu).Contains p) (noStack : ¬(stackRegion c.cpu).Contains p) :
    (finished c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have noChild : ¬(Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Contains p :=
    fun h => noStack (c.nested_region.2 p h)
  have noLocal : ¬(localRegion c.cpu).Contains p := fun h => noStack (c.local_region.2 p h)
  have addr : (called c.cpu).reg 12 = (outputRegion c.cpu).base := (prepared c).output
  rw [c.finished_memory, returned.memory, addr, writeLimbs, writeWords_outside _ _ _ _ _
    (caller_outside_delta _ c.outputValid _ noOutput), save_outside _ c.nested_region.1 _ noChild]
  exact (prepared c).outside p (caller_outside_delta _ c.local_region.1 _ noLocal)

theorem result_of_schedule {base : Addr} (c : Invocation base) {out : CPU} {w : Words}
    {a b d : List (List Crypto.RISCV64.Access)} (path : Path c a b d)
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) w)
    (same : BorrowAgreement (scope base c.cpu).protected (finished c.cpu) out) : Result c out := by
  have output := (congrArg encode (result_words c returned same)).trans (serial_value c w returned)
  have reg (r : Reg) : out.reg r = (finished c.cpu).reg r := by simp only [CPU.reg, same.registers]
  have tailKeeps : ∀ i ∈ afterCall, i.target ≠ some 10#5 := by decide +kernel
  have status : (finished c.cpu).reg 10#5 = 0 :=
    (path.tail.keeps_register 10#5 tailKeeps).trans returned.status
  refine ⟨output, (reg _).trans status, same.pc.symm.trans (c.return_pc w returned), (reg _).trans (c.finished_sp w returned),
    fun i => (reg _).trans (c.saved w returned i), fun r hit => (reg r).trans (preserved_fixed path r hit), ?_⟩
  intro p held outside
  exact (same.memory p held).symm.trans
    (outside_writes c returned p (fun h => outside (.inl h)) (fun h => outside (.inr h)))

end Crypto.BlsFpCanonical.RISCV64.StandardCall
