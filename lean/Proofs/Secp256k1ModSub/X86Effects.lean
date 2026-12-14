import Proofs.ModularSub.LimbArithmetic
import Models.Secp256k1ModSubImage
import Proofs.Ed25519ScalarAdd.X86Call
import Proofs.ModularAdd.X86Serial

namespace Crypto.Secp256k1.ModSub.X86_64

open X86 Crypto.P256.ModAdd
open Crypto.Ed25519.ScalarAdd.X86_64 (atReg saveResult coreClobbered limbsInRegisters readLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand)
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr)
open Crypto.Poly1305 (addWord addWord_result)
open Crypto.Poly1305.X86_64 (step_mov step_add_operand step_adc_operand adc_carry add_carry)
open Crypto.X86_64 (byteView_read64)
open Crypto.P256.ModAdd.X86_64 (decodeChunk)

def inputLoads : List Instr := Crypto.Ed25519.ScalarAdd.X86_64.loadsAdd.take 4

def difference : List Instr := inputLoads ++
  [⟨.bin .sub .q (.reg .r8) (atReg .rsi 0#64), 3⟩,
   ⟨.bin .sbb .q (.reg .r9) (atReg .rsi 8#64), 4⟩,
   ⟨.bin .sbb .q (.reg .r10) (atReg .rsi 16#64), 4⟩,
   ⟨.bin .sbb .q (.reg .r11) (atReg .rsi 24#64), 4⟩,
   ⟨.bin .sbb .q (.reg .rax) (.reg .rax), 3⟩]

def correction : List Instr :=
  [⟨.bin .add .q (.reg .r8) (atReg .rdx 0#64), 3⟩,
   ⟨.bin .adc .q (.reg .r9) (atReg .rdx 8#64), 4⟩,
   ⟨.bin .adc .q (.reg .r10) (atReg .rdx 16#64), 4⟩,
   ⟨.bin .adc .q (.reg .r11) (atReg .rdx 24#64), 4⟩]

def testBorrow : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩

def choose : List Instr :=
  [⟨.cmov .e .q .r8 (atReg .rcx 0#64), 4⟩,
   ⟨.cmov .e .q .r9 (atReg .rcx 8#64), 5⟩,
   ⟨.cmov .e .q .r10 (atReg .rcx 16#64), 5⟩,
   ⟨.cmov .e .q .r11 (atReg .rcx 24#64), 5⟩]

def code : List Instr := difference ++ saveResult ++ correction ++ [testBorrow] ++ choose ++ saveResult ++ [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, returnInstr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem code_exact : instructions.mapM decodeChunk = some code := by decide +kernel

private theorem xor_clear (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    out.regs = s.regs.set .rax 0 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.writeView, Value.trunc, Size.mask]

private def borrowMask (borrow : Bool) : Word := if borrow then 18446744073709551615#64 else 0#64

private theorem and_q_mask (word : Word) : word &&& Size.q.mask = word := by
  change word &&& 18446744073709551615#64 = word
  bv_kernel

private theorem subtract_self (word : Word) (borrow : Bool) : (subWord word word borrow).1 = borrowMask borrow := by
  have value := subWord_value word word borrow
  have bound := (subWord word word borrow).1.isLt
  apply BitVec.eq_of_toNat_eq
  cases borrow
  · cases carry : (subWord word word false).2 <;>
      simp [borrowMask, carry, B] at value bound ⊢ <;> omega
  · cases carry : (subWord word word true).2 <;>
      simp [borrowMask, carry, B] at value bound ⊢ <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem difference_effect (s : Cpu) (live : s.ms = none) :
    let result := subLimbs (readLimbs s.mem (s.regs.get .rdi)) (readLimbs s.mem (s.regs.get .rsi))
    let out := execute difference s
    limbsInRegisters out = result.1 ∧ out.regs.get .rax = borrowMask result.2 ∧
      out.mem = s.mem ∧ out.ms = none ∧ ∀ r ∉ coreClobbered, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [difference, inputLoads, Crypto.Ed25519.ScalarAdd.X86_64.loadsAdd, execute,
    step_mov, step_sub_operand, step_sbb_operand, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.setRip, Cpu.readMem,
    atReg, fromReg, Ea.addr, Ea.offset, Value.readHigh8, Value.trunc, Value.writeView, Regs.get_set_ne,
    Regs.get_set_same, byteView_read64, readLimbs, limbsInRegisters, subLimbs, and_q_mask, subtract_self,
    Crypto.P256.ModAdd.X86_64.sub_borrow, Crypto.P256.ModAdd.X86_64.sbb_borrow]
  intro r preserved
  simp only [coreClobbered, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
  obtain ⟨na, n8, n9, n10, n11⟩ := preserved
  simp [Regs.get_set_ne, Ne.symm na, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem correction_effect (s : Cpu) (live : s.ms = none) :
    let result := addLimbs (limbsInRegisters s) (readLimbs s.mem (s.regs.get .rdx))
    let out := execute correction s
    limbsInRegisters out = result.1 ∧ out.regs.get .rax = s.regs.get .rax ∧
      out.mem = s.mem ∧ out.ms = none ∧ ∀ r ∉ coreClobbered, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [correction, execute, step_add_operand, step_adc_operand,
    live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.setRip, Cpu.readMem, atReg, fromReg, Ea.addr, Ea.offset,
    Value.readHigh8, Value.trunc, Value.writeView, Regs.get_set_ne, Regs.get_set_same, byteView_read64,
    readLimbs, limbsInRegisters, addLimbs, adc_carry, add_carry]
  intro r preserved
  simp only [coreClobbered, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
  obtain ⟨_, n8, n9, n10, n11⟩ := preserved
  simp [Regs.get_set_ne, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11]

private theorem step_cmove (s : Cpu) (dst : GPR) (src : Operand) (len : Nat) (live : s.ms = none)
    (unlocked : src.locked = false) (taken : s.flags.zf = true) :
    step ⟨.cmov .e .q dst src, len⟩ s =
      (s.setReg .q dst (s.readOperand .q (s.rip + BitVec.ofNat 64 len) src)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cc.eval, taken]

private theorem step_cmovne (s : Cpu) (dst : GPR) (src : Operand) (len : Nat) (live : s.ms = none)
    (unlocked : src.locked = false) (notTaken : s.flags.zf = false) :
    step ⟨.cmov .e .q dst src, len⟩ s =
      (s.setReg .q dst (s.getReg .q dst)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cc.eval, notTaken]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem choose_effect (s : Cpu) (live : s.ms = none) :
    let out := execute choose s
    limbsInRegisters out = (if s.flags.zf then readLimbs s.mem (s.regs.get .rcx) else limbsInRegisters s) ∧
      out.mem = s.mem ∧ out.ms = none ∧ ∀ r ∉ coreClobbered, out.regs.get r = s.regs.get r := by
  cases flag : s.flags.zf <;>
    simp (config := {decide := true}) [choose, execute, step_cmove, step_cmovne, live, flag, Op.lockIllegal,
      Operand.locked, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.getReg,
      Cpu.setRip, Cpu.readMem, atReg, fromReg, Ea.addr, Ea.offset, Value.readHigh8, Value.trunc,
      Value.writeView, and_q_mask, Regs.get_set_ne, Regs.get_set_same, byteView_read64, readLimbs, limbsInRegisters]
  all_goals
    intro r preserved
    simp only [coreClobbered, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
    obtain ⟨_, n8, n9, n10, n11⟩ := preserved
    simp [Regs.get_set_ne, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11]

theorem test_effect (s : Cpu) (live : s.ms = none) (borrow : Bool)
    (mask : s.regs.get .rax = borrowMask borrow) :
    let out := step testBorrow s
    out.flags.zf = !borrow ∧ out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  cases borrow <;>
    simp (config := {decide := true}) [testBorrow, step, Cpu.stopped, live, Op.lockIllegal,
      Operand.locked, Cpu.readOperand, Value.trunc, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Flags.logic, Flags.fromResult, and_q_mask, mask, borrowMask]

open Crypto.Ed25519.ScalarAdd.X86_64 (stores_effect read_stored keep_modulus read_unmodified writeLimbs)
open Crypto.ChaCha20.X86_64 (return_effect)

attribute [local irreducible] difference saveResult correction choose

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6500000 in
theorem serial_effect (s : Cpu) (live : s.ms = none)
    (modulusSeparate : ∀ i : Fin 32, 32 ≤ (s.regs.get .rdx + BitVec.ofNat 64 i.val - s.regs.get .rcx).toNat)
    (returnSeparate : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rcx).toNat)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let a := readLimbs s.mem (s.regs.get .rdi)
    let b := readLimbs s.mem (s.regs.get .rsi)
    let m := readLimbs s.mem (s.regs.get .rdx)
    let output := s.regs.get .rcx
    let out := execute code s
    Crypto.X86_64.byteView out.mem =
        writeLimbs (writeLimbs (Crypto.X86_64.byteView s.mem) output (subLimbs a b).1)
          output (subtractResidues a b m) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      out.regs.get .rax = 0 ∧ ∀ r ∉ .rsp :: coreClobbered, out.regs.get r = s.regs.get r := by
  let a := readLimbs s.mem (s.regs.get .rdi)
  let b := readLimbs s.mem (s.regs.get .rsi)
  let m := readLimbs s.mem (s.regs.get .rdx)
  let output := s.regs.get .rcx
  let diff := subLimbs a b
  let subtracted := execute difference s
  let saved := execute saveResult subtracted
  let corrected := execute correction saved
  let tested := step testBorrow corrected
  let chosen := execute choose tested
  let body := execute saveResult chosen
  obtain ⟨diffValue, borrow, diffMem, diffLive, diffRegs⟩ := difference_effect s live
  obtain ⟨stored, savedRegs, _, savedLive⟩ := stores_effect subtracted diffLive
  have savedMemory : Crypto.X86_64.byteView saved.mem =
      writeLimbs (Crypto.X86_64.byteView s.mem) output diff.1 := by
    rw [stored, diffMem, diffRegs .rcx (by simp [coreClobbered]), diffValue]
  have savedRegisters (r : GPR) (kept : r ∉ coreClobbered) : saved.regs.get r = s.regs.get r := by
    rw [savedRegs]
    exact diffRegs r kept
  have savedValue : limbsInRegisters saved = diff.1 := by
    unfold limbsInRegisters
    rw [savedRegs]
    exact diffValue
  have modValue : readLimbs saved.mem (saved.regs.get .rdx) = m := by
    rw [savedRegisters .rdx (by simp [coreClobbered])]
    exact keep_modulus s saved.mem diff.1 savedMemory modulusSeparate
  obtain ⟨addition, mask, correctedMem, correctedLive, correctedRegs⟩ := correction_effect saved savedLive
  have maskValue : corrected.regs.get .rax = borrowMask diff.2 := by
    rw [mask, savedRegs]
    exact borrow
  rw [savedValue, modValue] at addition
  obtain ⟨zero, testedMem, testedRegs, testedLive⟩ := test_effect corrected correctedLive diff.2 maskValue
  have testedRegisters (r : GPR) (kept : r ∉ coreClobbered) : tested.regs.get r = s.regs.get r := by
    rw [testedRegs, correctedRegs r kept, savedRegisters r kept]
  have original : readLimbs tested.mem (tested.regs.get .rcx) = diff.1 := by
    rw [testedMem, correctedMem, testedRegisters .rcx (by simp [coreClobbered])]
    exact read_stored s output diff.1 saved.mem savedMemory
  have added : limbsInRegisters tested = (addLimbs diff.1 m).1 := by
    unfold limbsInRegisters
    rw [testedRegs]
    exact addition
  obtain ⟨selected, chosenMem, chosenLive, chosenRegs⟩ := choose_effect tested testedLive
  have finalValue : limbsInRegisters chosen = subtractResidues a b m := by
    rw [selected, zero, original, added]
    change (if !diff.2 then diff.1 else (addLimbs diff.1 m).1) =
      (if diff.2 then (addLimbs diff.1 m).1 else diff.1)
    cases diff.2 <;> rfl
  have chosenRegisters (r : GPR) (kept : r ∉ coreClobbered) : chosen.regs.get r = s.regs.get r :=
    (chosenRegs r kept).trans (testedRegisters r kept)
  obtain ⟨bodyMem, bodyRegs, _, bodyLive⟩ := stores_effect chosen chosenLive
  rw [chosenRegisters .rcx (by simp [coreClobbered]), finalValue, chosenMem, testedMem, correctedMem, savedMemory] at bodyMem
  have stack : body.regs.get .rsp = s.regs.get .rsp := by
    rw [bodyRegs]
    exact chosenRegisters .rsp (by simp [coreClobbered])
  have returnWord : body.mem.readSize .q (body.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, byteView_read64, byteView_read64, bodyMem,
      read_unmodified _ _ _ _ returnSeparate, read_unmodified _ _ _ _ returnSeparate]
  change body.ms = none at bodyLive
  let cleared := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ body
  obtain ⟨clearRegs, clearMem, clearLive⟩ := xor_clear body bodyLive
  change cleared.regs = body.regs.set .rax 0 at clearRegs
  change cleared.mem = body.mem at clearMem
  have clearStack : cleared.regs.get .rsp = s.regs.get .rsp := by
    rw [clearRegs]
    simpa [Regs.get_set_ne] using stack
  change cleared.ms = none at clearLive
  have clearWord : cleared.mem.readSize .q (cleared.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [clearMem, clearStack]
    simpa [stack] using returnWord
  have ready : cleared.stopped = false := by simp [Cpu.stopped, clearLive]
  have last := return_effect cleared ready (clearWord ▸ returns)
  have finish : execute code s = step returnInstr cleared := by
    simp only [code, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  dsimp only
  rw [finish, last]
  refine ⟨by simpa [clearMem] using bodyMem, clearLive, clearWord, by simp [Regs.get_set_same, clearStack], ?_, ?_⟩
  · simp [Regs.get_set_ne, clearRegs, Regs.get_set_same]
  · intro r outside
    simp only [List.mem_cons, not_or] at outside
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm outside.1), clearRegs, Regs.get_set_ne _ _ _ _]
    · rw [bodyRegs]
      exact chosenRegisters r outside.2
    · have : r ≠ .rax := by
        intro eq
        apply outside.2
        simp [coreClobbered, eq]
      exact Ne.symm this

end Crypto.Secp256k1.ModSub.X86_64
