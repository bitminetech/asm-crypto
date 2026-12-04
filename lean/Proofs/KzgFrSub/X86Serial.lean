import Proofs.KzgFrSub.X86Effects
import Proofs.KzgFrSub.Limbs

namespace Crypto.Kzg.FrSub.X86_64

open X86 Crypto.P256.ModAdd
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs wordAt read_unmodified)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect fromReg)
open Crypto.Poly1305.X86_64 (saveWord step_mov)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 8192 in
theorem stores_effect (s : Cpu) (live : s.ms = none) :
    let out := execute stores s
    byteView out.mem = writeLimbs (byteView s.mem) (s.regs.get .rdi) (limbsInRegisters s) ∧
      out.regs = s.regs ∧ out.ms = none := by
  simp (config := {decide := true}) [stores, execute, saveWord, step_mov, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    fromReg, BitVec.add_assoc, writeLimbs, writeWords, wordAt, limbsInRegisters, byteView_write64]

def clobbers : List GPR := [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11]

private theorem add_zero (w : Word) : Crypto.Poly1305.addWord w 0#64 false = (w, false) := by
  have equation := Crypto.Poly1305.addWord_value w 0#64 false
  have inputBound := w.isLt
  have outputBound := (Crypto.Poly1305.addWord w 0#64 false).1.isLt
  have flag : (Crypto.Poly1305.addWord w 0#64 false).2 = false := by
    cases q : (Crypto.Poly1305.addWord w 0#64 false).2
    · rfl
    · simp [q, Crypto.Poly1305.radix] at equation
      omega
  simp only [flag, Bool.toNat_false, Nat.mul_zero, BitVec.toNat_zero, Nat.add_zero] at equation
  exact Prod.ext (BitVec.eq_of_toNat_eq equation) flag

private theorem residue_with_mask (difference : Words) (m : Words) (borrow : Bool) :
    (addLimbs difference (maskedWords m borrow)).1 =
      if borrow then (addLimbs difference m).1 else difference := by
  cases borrow
  · cases difference
    simp [maskedWords, addLimbs, add_zero]
  · rfl

def body : List Instr := difference ++ constants ++ correction ++ stores

attribute [local irreducible] difference constants correction stores

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem serial_effect (s : Cpu) (live : s.ms = none)
    (pool : readLimbs s.mem (constantAddr s.rip) = modulusWords)
    (returnSeparate : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let a := readLimbs s.mem (s.regs.get .rsi)
    let b := readLimbs s.mem (s.regs.get .rdx)
    let out := execute program s
    byteView out.mem = writeLimbs (byteView s.mem) (s.regs.get .rdi) (subtractResidues a b modulusWords) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      ∀ r ∉ .rsp :: clobbers, out.regs.get r = s.regs.get r := by
  let a := readLimbs s.mem (s.regs.get .rsi)
  let b := readLimbs s.mem (s.regs.get .rdx)
  let diff := subLimbs a b
  let reduced := execute difference s
  let maskPrepared := execute constants reduced
  let corrected := execute correction maskPrepared
  let stored := execute stores corrected
  obtain ⟨diffValue, borrow, reducedPC, reducedMem, reducedLive, reducedRegs⟩ := difference_effect s live
  obtain ⟨masked, sameDiff, maskedMem, maskedLive, maskedRegs⟩ :=
    constants_effect s.rip reduced reducedLive reducedPC diff.2 borrow
  obtain ⟨correctedValue, correctedMem, correctedLive, correctedRegs⟩ := correction_effect maskPrepared maskedLive
  rw [sameDiff, diffValue, masked, reducedMem, pool, residue_with_mask] at correctedValue
  have result : limbsInRegisters corrected = subtractResidues a b modulusWords := correctedValue
  have preserved (r : GPR) (kept : r ∉ clobbers) : corrected.regs.get r = s.regs.get r := by
    have diffKept : r ∉ coreClobbered := by
      simp only [clobbers, coreClobbered, List.mem_cons, List.not_mem_nil, or_false, not_or] at kept ⊢
      exact ⟨kept.2.2.1, kept.1, kept.2.1, kept.2.2.2.2.1, kept.2.2.2.2.2.1⟩
    have maskKept : r ∉ ([.rsi, .r10, .r11, .rdx] : List GPR) := by
      simp only [clobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at kept ⊢
      exact ⟨kept.2.2.2.1, kept.2.2.2.2.2.2.1, kept.2.2.2.2.2.2.2, kept.2.2.1⟩
    exact (correctedRegs r diffKept).trans ((maskedRegs r maskKept).trans (reducedRegs r diffKept))
  obtain ⟨memory, registers, storedLive⟩ := stores_effect corrected correctedLive
  rw [result, preserved .rdi (by simp [clobbers]), correctedMem, maskedMem, reducedMem] at memory
  have stack : stored.regs.get .rsp = s.regs.get .rsp := by
    rw [registers]
    exact preserved .rsp (by simp [clobbers])
  have returnWord : stored.mem.readSize .q (stored.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, byteView_read64, byteView_read64, memory, read_unmodified _ _ _ _ returnSeparate]
  change stored.ms = none at storedLive
  have ready : stored.stopped = false := by simp [Cpu.stopped, storedLive]
  have last := return_effect stored ready (returnWord ▸ returns)
  have finish : execute program s = step returnInstr stored := by
    simp only [program, execute, List.foldl_append, List.foldl_cons, List.foldl_nil, stored, corrected, maskPrepared, reduced]
  dsimp only
  rw [finish, last]
  refine ⟨memory, storedLive, returnWord, by simp [Regs.get_set_same, stack], ?_⟩
  intro r outside
  simp only [List.mem_cons, not_or] at outside
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm outside.1), registers]
  exact preserved r outside.2

end Crypto.Kzg.FrSub.X86_64
