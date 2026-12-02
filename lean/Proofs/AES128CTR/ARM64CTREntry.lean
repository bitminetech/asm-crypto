import Proofs.AES128CTR.ARM64CounterBatch
import Proofs.AES128CTR.ARM64Entry

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem read64_eq_of_cells restoreState restored_register savedRegister
  writeWords_canRead writeWords_outside writeWords_word)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave enter_caller leave_caller releaseLocals reserveLocals)

private def move (dst src : Arm64.Reg) : Arm64.Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def xorArguments : List Arm64.Instr :=
  [move .x19 .x0, move .x20 .x2, move .x21 .x3, move .x22 .x4, move .x23 .x5]

def ctrExhausted : Arm64.Instr := .cbz .W64 false .x22 0x98#64

theorem xor_arguments_bound :
    ((ctrXorInstructions.drop 8).take 5).mapM decodeChunk = some xorArguments ∧
      ctrXorInstructions[0x40 / 4]?.bind decodeChunk = some ctrExhausted := by
  decide +kernel

theorem xor_arguments_effect (s : Arm64.State) :
    let out := runDecoded xorArguments s
    out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = s.readReg64 .x2 ∧
      out.readReg64 .x21 = s.readReg64 .x3 ∧ out.readReg64 .x22 = s.readReg64 .x4 ∧
      out.readReg64 .x23 = s.readReg64 .x5 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 20#64 := by
  simp (config := {decide := true}) [xorArguments, move, runDecoded, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem exhausted_effect (s : Arm64.State) :
    runDecoded [ctrExhausted] s =
      s.setPC (s.pc + (if s.readReg64 .x22 = 0#64 then 0x98#64 else 4#64)) := by
  by_cases empty : s.readReg64 .x22 = 0#64 <;>
    simp [ctrExhausted, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg, Arm64.State.setPC,
      Arm64.State.advancePC, empty]

structure CtrXorEntryAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : savedFrame s &&& 15#64 = 0#64
  savedWrite : ∀ i : Fin 12, s.mem.canWrite (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  counterRead : ∀ i : Fin 2, s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  counterOutsideFrame : ∀ (i : Fin 2) (j : Fin 8), 96 ≤
    ((s.readReg64 .x1 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - savedFrame s).toNat

def ctrXorEntry (s : Arm64.State) : Arm64.State :=
  runDecoded loadCounterCode (runDecoded xorArguments (runDecoded (callerEnter ctrXorLocals) s))

set_option maxRecDepth 4096 in
theorem ctr_xor_entry_effect (s : Arm64.State) (access : CtrXorEntryAccess s) :
    let out := ctrXorEntry s
    counterRegisters out = readCounter s.mem (s.readReg64 .x1) ∧
      out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = s.readReg64 .x2 ∧
      out.readReg64 .x21 = s.readReg64 .x3 ∧ out.readReg64 .x22 = s.readReg64 .x4 ∧
      out.readReg64 .x23 = s.readReg64 .x5 ∧ out.mem = frameMem s 96#64 ∧
      out.sp = savedFrame s - 64#64 ∧ out.status = s.status ∧ out.pc = s.pc + 64#64 := by
  let frame := reserveLocals (enteredState s 96#64) ctrXorLocals
  let args := runDecoded xorArguments frame
  obtain ⟨schedule, source, target, count, mode, pointer, mem, stack, status, pc⟩ := xor_arguments_effect frame
  have frameMemEq : frame.mem = frameMem s 96#64 := rfl
  have pointerEq : frame.readReg64 .x1 = s.readReg64 .x1 := rfl
  have argMem : args.mem = frameMem s 96#64 := mem.trans frameMemEq
  have argPointer : args.readReg64 .x1 = s.readReg64 .x1 := pointer.trans pointerEq
  have allowed (i : Fin 2) : args.mem.canRead (args.readReg64 .x1 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [argMem, argPointer]
    exact writeWords_canRead _ _ _ _ _ _ (access.counterRead i)
  have high : args.mem.canRead (args.readReg64 .x1) 8 = true := by simpa using allowed 0
  have low : args.mem.canRead (args.readReg64 .x1 + 8#64) 8 = true := allowed 1
  obtain ⟨value, loaded, sp, live, ready⟩ := load_counter_effect args high low
  have regs := decoded_register_frame ctrRegisters loadCounterCode args (by decide +kernel)
  have counterWord (i : Fin 2) : args.mem.read64 (args.readReg64 .x1 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.readReg64 .x1 + BitVec.ofNat 64 (8 * i.val)) := by
    rw [argMem, argPointer]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (access.counterOutsideFrame i j))
  have framePC : frame.pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    simp [BitVec.add_assoc]
  unfold ctrXorEntry
  rw [enter_caller s ctrXorLocals access.aligned access.frameAligned access.savedWrite]
  refine ⟨?_, (regs.regs 19 (by decide)).trans schedule, (regs.regs 20 (by decide)).trans source,
    (regs.regs 21 (by decide)).trans target, (regs.regs 22 (by decide)).trans count, (regs.regs 23 (by decide)).trans mode,
    loaded.trans argMem, sp.trans stack, live.trans status, ?_⟩
  · change counterRegisters (runDecoded loadCounterCode args) = _
    rw [value]
    have first : args.mem.read64 (args.readReg64 .x1) = s.mem.read64 (s.readReg64 .x1) := by simpa using counterWord 0
    have second : args.mem.read64 (args.readReg64 .x1 + 8#64) = s.mem.read64 (s.readReg64 .x1 + 8#64) := counterWord 1
    unfold readCounter
    rw [first, second]
  · change (runDecoded loadCounterCode args).pc = _
    rw [ready, pc, framePC]
    simp [BitVec.add_assoc]

def executeEmptyXor (s : Arm64.State) : Arm64.State :=
  runDecoded (callerLeave ctrXorLocals) (runDecoded [ctrExhausted] (ctrXorEntry s))

set_option maxRecDepth 4096 in
private theorem empty_xor_frame (s ready : Arm64.State) (access : CtrXorEntryAccess s)
    (savedRead : ∀ i : Fin 12, s.mem.canRead (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (mem : ready.mem = frameMem s 96#64) (sp : ready.sp = savedFrame s - 64#64)
    (live : ready.status = s.status) :
    let out := runDecoded (callerLeave ctrXorLocals) ready
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.mem = frameMem s 96#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, 96 ≤ (p - savedFrame s).toNat → out.mem.cells p = s.mem.cells p) := by
  let released := releaseLocals ready ctrXorLocals
  have releasedSP : released.sp = savedFrame s := by
    change ready.sp + 64#64 = _
    rw [sp]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have releasedMem : released.mem = frameMem s 96#64 := mem
  have aligned : ((ready.sp + ctrXorLocals.zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change (released.sp &&& 15#64 == 0#64) = true
    rw [releasedSP, access.frameAligned]
    rfl
  have grant (i : Fin 12) : ready.mem.canRead
      (ready.sp + ctrXorLocals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change released.mem.canRead (released.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [releasedSP, releasedMem]
    exact writeWords_canRead _ _ _ _ _ _ (savedRead i)
  have saved (i : Fin 12) : released.mem.read64 (released.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    rw [releasedSP, releasedMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  dsimp only
  rw [leave_caller ready ctrXorLocals aligned grant]
  refine ⟨saved 1, ?_, live, releasedMem, ?_, ?_⟩
  · change released.sp + 96#64 = _
    simp [releasedSP, savedFrame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro i
    exact (restored_register released 96#64 i).trans (saved i)
  · intro p away
    change released.mem.cells p = s.mem.cells p
    rw [releasedMem]
    exact writeWords_outside _ _ _ _ _ away

attribute [local irreducible] ctrXorEntry

set_option maxRecDepth 4096 in
theorem empty_xor_effect (s : Arm64.State) (access : CtrXorEntryAccess s)
    (savedRead : ∀ i : Fin 12, s.mem.canRead (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (empty : s.readReg64 .x4 = 0#64) :
    let branched := runDecoded [ctrExhausted] (ctrXorEntry s)
    let out := executeEmptyXor s
    branched.pc = s.pc + 0xd8#64 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.mem = frameMem s 96#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, 96 ≤ (p - savedFrame s).toNat → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨_, _, _, _, count, _, mem, sp, status, pc⟩ := ctr_xor_entry_effect s access
  have branch := exhausted_effect (ctrXorEntry s)
  rw [count, empty, if_pos rfl] at branch
  unfold executeEmptyXor
  dsimp only
  rw [branch]
  let ready := (ctrXorEntry s).setPC ((ctrXorEntry s).pc + 0x98#64)
  refine ⟨?_, empty_xor_frame s ready access savedRead mem sp status⟩
  change (ctrXorEntry s).pc + 0x98#64 = _
  rw [pc]
  simp [BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
