import Proofs.AES128GHASH.X86.Platform
import Proofs.AES128CTR.X86PlatformFrame
import Proofs.AES128GCMAE.X86CtrMemory

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ObservedByte ReadsAgree platformState)
open Crypto.HMACSHA256.X86_64 (LocalInstruction copyByte copyByte_empty storeWord storeWord_empty)

abbrev hashObserve := AES128GHASH.X86_64.accesses

private theorem copy_step (s : Cpu) (live : s.ms = none) (count : s.regs.get .rcx ≠ 0#64) :
    let delta := if s.flags.df then -1#64 else 1#64
    step copyByte s = { s with
      regs := (((s.regs.set .rsi (s.regs.get .rsi + delta)).set .rdi
        (s.regs.get .rdi + delta)).set .rcx (s.regs.get .rcx - 1#64))
      mem := s.mem.write (s.regs.get .rdi) (s.mem.read (s.regs.get .rsi)) } := by
  simp (config := {decide := true}) [copyByte, X86.step, Cpu.stopped, Cpu.setRip, live, count,
    RepPrefix.terminates, stringIter, Size.bytes, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Value.writeView,
    Mem.readSize, Mem.readN, Mem.writeSize, Mem.writeN, BitVec.setWidth_setWidth_of_le]

private theorem clear_step (s : Cpu) (live : s.ms = none) (count : s.regs.get .rcx ≠ 0#64) :
    let delta := if s.flags.df then -8#64 else 8#64
    step storeWord s = { s with
      regs := (s.regs.set .rdi (s.regs.get .rdi + delta)).set .rcx (s.regs.get .rcx - 1#64)
      mem := s.mem.writeSize .q (s.regs.get .rdi) (s.regs.get .rax) } := by
  simp (config := {decide := true}) [storeWord, X86.step, Cpu.stopped, Cpu.setRip, live, count,
    RepPrefix.terminates, stringIter, Size.bytes, Cpu.writeMem, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc]
  rw [show Size.q.mask = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

private theorem copy_effect (s : Cpu) (other : Mem) (data : List DataAccess) (live : s.ms = none)
    (seen : hashObserve s copyByte = some data) (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step copyByte s).mem = effect.apply s.mem ∧
      step copyByte {s with mem := other} = {(step copyByte s) with mem := effect.apply other} := by
  by_cases empty : s.regs.get .rcx = 0#64
  · rw [copyByte_empty s live empty, copyByte_empty {s with mem := other} live empty]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  have records : data = [⟨false, s.regs.get .rsi, 1⟩, ⟨true, s.regs.get .rdi, 1⟩] := by
    simpa only [hashObserve, AES128GHASH.X86_64.accesses, Crypto.HMACSHA256.X86_64.localAccesses,
      copyByte, if_neg empty, Option.some.injEq] using seen.symm
  have source : other.read (s.regs.get .rsi) = s.mem.read (s.regs.get .rsi) := by
    apply reads
    rw [records]
    exact ⟨⟨false, s.regs.get .rsi, 1⟩, by simp, rfl, 0, by change 0 < 1; decide, by simp⟩
  rw [copy_step s live empty, copy_step {s with mem := other} live empty]
  let effect := MemoryEffect.write .b (s.regs.get .rdi) ((s.mem.read (s.regs.get .rsi)).setWidth 64)
  have memory (m : Mem) : effect.apply m = m.write (s.regs.get .rdi) (s.mem.read (s.regs.get .rsi)) := by
    simp [effect, MemoryEffect.apply, Mem.writeSize, Mem.writeN, Size.bytes, BitVec.setWidth_setWidth_of_le]
  refine ⟨effect, ?_, (memory _).symm, ?_⟩
  · intro p hit
    rw [records]
    exact ⟨⟨true, s.regs.get .rdi, 1⟩, by simp, rfl, hit⟩
  · simp only [memory, source]

private theorem clear_effect (s : Cpu) (other : Mem) (data : List DataAccess) (live : s.ms = none)
    (seen : hashObserve s storeWord = some data) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step storeWord s).mem = effect.apply s.mem ∧
      step storeWord {s with mem := other} = {(step storeWord s) with mem := effect.apply other} := by
  by_cases empty : s.regs.get .rcx = 0#64
  · rw [storeWord_empty s live empty, storeWord_empty {s with mem := other} live empty]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  have records : data = [⟨true, s.regs.get .rdi, 8⟩] := by
    simpa only [hashObserve, AES128GHASH.X86_64.accesses, Crypto.HMACSHA256.X86_64.localAccesses,
      storeWord, if_neg empty, Option.some.injEq] using seen.symm
  rw [clear_step s live empty, clear_step {s with mem := other} live empty]
  refine ⟨.write .q (s.regs.get .rdi) (s.regs.get .rax), ?_, rfl, rfl⟩
  intro p hit
  rw [records]
  exact ⟨⟨true, s.regs.get .rdi, 8⟩, by simp, rfl, hit⟩

theorem hash_memory_effect {i : Instr} (form : AES128GHASH.X86_64.LocalForm i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (seen : hashObserve s i = some data) (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases df : s.flags.df with
  | false => exact form.memory_effect s m data live df seen reads
  | true =>
    cases form with
    | common h =>
      cases h with
      | copy eq => subst i; exact copy_effect s m data live seen reads
      | clear eq => subst i; exact clear_effect s m data live seen
      | scalar known =>
        exact Crypto.X86_64.scalar_memory_effect i s m data known
          ((AES128GHASH.X86_64.common_accesses (.scalar known)).trans (Crypto.HMACSHA256.X86_64.scalar_accesses known) ▸ seen) reads
      | call d eq =>
        exact ctr_memory_effect (.call d eq) s m data live
          (by subst i; exact seen) reads
      | select eq =>
        subst i
        refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
          simp [X86.step, Cpu.stopped, live, MemoryEffect.apply, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip]
    | sar same | neg same | shld same | shrd same =>
      subst i
      refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp (config := {decide := true}) [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
          Operand.isMem, Operand.isImm, dshiftEncodable, dshiftMemUndefined, Flags.shiftCount, Size.bits,
          Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, MemoryEffect.apply]

theorem hash_platform {i : Instr} (form : AES128GHASH.X86_64.LocalForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases df : s.flags.df with
  | false => exact form.platform s live df
  | true =>
    cases form with
    | common h =>
      cases h with
      | scalar known => exact Crypto.X86_64.scalar_platform_frame i s known
      | call d eq => exact (Crypto.AES128CTR.X86_64.CtrLocalForm.call d eq).platform s live
      | copy eq =>
        subst i
        by_cases empty : s.regs.get .rcx = 0
        · rw [copyByte_empty s live empty]; rfl
        · rw [copy_step s live empty]; rfl
      | clear eq =>
        subst i
        by_cases empty : s.regs.get .rcx = 0
        · rw [storeWord_empty s live empty]; rfl
        · rw [clear_step s live empty]; rfl
      | select eq =>
        subst i
        simp [X86.step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, platformState]
    | sar same | neg same | shld same | shrd same =>
      subst i
      simp (config := {decide := true}) [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Operand.isImm, dshiftEncodable, dshiftMemUndefined, Flags.shiftCount, Flags.dshiftRes, Flags.subResult, Value.trunc_q,
        Size.bits, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
        Flags.logic, Flags.fromResult, Flags.neg, Flags.sub, platformState] <;> rfl

end Crypto.AES128GCMAE.X86_64
