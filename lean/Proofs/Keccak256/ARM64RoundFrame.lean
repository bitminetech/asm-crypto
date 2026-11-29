import Proofs.Keccak256.ARM64RoundExecution
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported

def OutsideFrameWords (frame p : Address) : Prop :=
  ∀ word < 50, ∀ i : Fin 8, p ≠ wordAddress frame word + BitVec.ofNat 64 i.val

structure StepFrame (before after : Arm64.State) : Prop where
  stack : after.sp = before.sp
  status : after.status = before.status
  pc : after.pc = before.pc + 4#64
  access : RoundAccess after
  outside : ∀ p, OutsideFrameWords before.sp p → after.mem.cells p = before.mem.cells p

private theorem unchanged_frame {cpu out : Arm64.State} (access : RoundAccess cpu)
    (sp : out.sp = cpu.sp) (status : out.status = cpu.status) (pc : out.pc = cpu.pc + 4#64)
    (memory : out.mem = cpu.mem) : StepFrame cpu out := by
  refine ⟨sp, status, pc, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [Arm64.State.spAligned, sp] using access.aligned
  · intro n bound
    rw [sp, memory]
    exact access.readable n bound
  · intro n bound
    rw [sp, memory]
    exact access.writable n bound
  · intro p _
    rw [memory]

private theorem stored_frame (cpu : Arm64.State) (access : RoundAccess cpu)
    (word : Nat) (inside : word < 50) (value : Address) :
    StepFrame cpu (cpu.setMem (cpu.mem.write64 (wordAddress cpu.sp word) value)).advancePC := by
  refine ⟨rfl, rfl, rfl, ⟨access.aligned, ?_, ?_⟩, ?_⟩
  · intro n fit
    exact canRead_write64 _ _ _ _ _ (access.readable n fit)
  · intro n fit
    simp [access.writable n fit]
  · intro p outside
    apply write64_cells_outside
    by_contra! near
    let j : Fin 8 := ⟨(p - wordAddress cpu.sp word).toNat, near⟩
    exact outside word inside j (address_reconstruct _ _).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
theorem roundInstruction_frame (cpu : Arm64.State) (access : RoundAccess cpu) (rc : UInt64)
    {instruction : Arm64.Instr} {commands : List Assignment}
    (table : ConstantAccess cpu rc instruction) (converted : roundInstruction instruction = some commands) :
    StepFrame cpu (Arm64.execInstWithSvc Arm64.noSyscalls instruction cpu) := by
  cases instruction with
  | ldr width size signed rt addr =>
    cases width <;> cases size <;> cases signed <;> try (simp [roundInstruction] at converted)
    cases addr with
    | Offset base offset =>
      cases base <;> try (simp [roundInstruction] at converted)
      obtain ⟨reg, encoded, more⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨cell, selected, _⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨dst, rfl, _, _⟩ := register_location encoded
      cases found : stackWord offset with
      | none => simp [stack, found] at selected
      | some word =>
        obtain ⟨inside, atOffset⟩ := stackWord_offset found
        have read : cpu.mem.canRead (cpu.sp + offset) 8 = true := by
          simpa only [wordAddress, atOffset] using access.readable word inside
        have exactStep : Arm64.execInstWithSvc Arm64.noSyscalls
            (.ldr .W64 .X64 false (.gpr dst) (.Offset .sp offset)) cpu =
            (cpu.writeReg64 (.gpr dst) (cpu.mem.read64 (cpu.sp + offset))).advancePC := by
          simp [Arm64.execInstWithSvc, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
            Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, access.aligned, read]
        rw [exactStep]
        exact unchanged_frame access (by simp) (by simp) (by simp) (by simp)
    | PostIndex base offset =>
      by_cases post : base = .x6 ∧ offset = 8#64
      · obtain ⟨rfl, rfl⟩ := post
        obtain ⟨reg, encoded, _⟩ := Option.bind_eq_some_iff.mp converted
        obtain ⟨dst, rfl, _, _⟩ := register_location encoded
        let next := cpu.writeReg64 .x6 (cpu.readReg64 .x6 + 8#64)
        have exactStep : Arm64.execInstWithSvc Arm64.noSyscalls
            (.ldr .W64 .X64 false (.gpr dst) (.PostIndex .x6 8#64)) cpu =
            (next.writeReg64 (.gpr dst) rc.toBitVec).advancePC := by
          simp [Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
            Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg,
            (table rfl).1, (table rfl).2, next]
        rw [exactStep]
        exact unchanged_frame access (by simp [next, Arm64.Reg.x6]) (by simp [next, Arm64.Reg.x6])
          (by simp [next, Arm64.Reg.x6]) (by simp [next, Arm64.Reg.x6])
      · simp [roundInstruction, post] at converted
    | _ => simp [roundInstruction] at converted
  | str size rt addr =>
    cases size <;> try (simp [roundInstruction] at converted)
    cases addr with
    | Offset base offset =>
      cases base <;> try (simp [roundInstruction] at converted)
      obtain ⟨cell, selected, more⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨reg, encoded, _⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨src, rfl, _, _⟩ := register_location encoded
      cases found : stackWord offset with
      | none => simp [stack, found] at selected
      | some word =>
        obtain ⟨inside, atOffset⟩ := stackWord_offset found
        rw [← atOffset]
        have write := access.writable word inside
        unfold wordAddress at write
        have exactStep : Arm64.execInstWithSvc Arm64.noSyscalls
            (.str .X64 (.gpr src) (.Offset .sp (BitVec.ofNat 64 (8 * word)))) cpu =
            (cpu.setMem (cpu.mem.write64 (wordAddress cpu.sp word) (cpu.readReg64 (.gpr src)))).advancePC := by
          simp [Arm64.execInstWithSvc, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
            Arm64.evalAddrMode, Arm64.Memory.writeSized, wordAddress, access.aligned, write]
        rw [exactStep]
        exact stored_frame cpu access word inside _
    | _ => simp [roundInstruction] at converted
  | ldp width signed first second addr =>
    cases width <;> cases signed <;> try (simp [roundInstruction] at converted)
    cases addr with
    | Offset base offset =>
      cases base <;> try (simp [roundInstruction] at converted)
      obtain ⟨r1, encoded1, h1⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨slot1, address1, h2⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨r2, encoded2, h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨slot2, address2, _⟩ := Option.bind_eq_some_iff.mp h3
      obtain ⟨dst1, rfl, _, _⟩ := register_location encoded1
      obtain ⟨dst2, rfl, _, _⟩ := register_location encoded2
      cases found1 : stackWord offset with
      | none => simp [stack, found1] at address1
      | some word1 =>
        cases found2 : stackWord (offset + 8#64) with
        | none => simp [stack, found2] at address2
        | some word2 =>
          obtain ⟨inside1, at1⟩ := stackWord_offset found1
          obtain ⟨inside2, at2⟩ := stackWord_offset found2
          have read1 : cpu.mem.canRead (cpu.sp + offset) 8 = true := by
            simpa only [wordAddress, at1] using access.readable word1 inside1
          have read2 : cpu.mem.canRead (cpu.sp + offset + 8#64) 8 = true := by
            simpa only [wordAddress, at2, BitVec.add_assoc] using access.readable word2 inside2
          have exactStep : Arm64.execInstWithSvc Arm64.noSyscalls
              (.ldp .W64 false (.gpr dst1) (.gpr dst2) (.Offset .sp offset)) cpu =
              ((cpu.writeReg64 (.gpr dst1) (cpu.mem.read64 (cpu.sp + offset))).writeReg64
                (.gpr dst2) (cpu.mem.read64 (cpu.sp + offset + 8#64))).advancePC := by
            simp only [Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
              Arm64.checkRegSPAligned, access.aligned, Arm64.evalAddrMode, read_sp]
            change (if !(cpu.mem.canRead (cpu.sp + offset) 8 && cpu.mem.canRead (cpu.sp + offset + 8#64) 8)
              then cpu.setStatus (.Exception "permission fault") else _) = _
            simp [read1, read2, Arm64.Memory.readSized, Arm64.State.writeReg]
          rw [exactStep]
          exact unchanged_frame access (by simp) (by simp) (by simp) (by simp)
    | _ => simp [roundInstruction] at converted
  | extr width dst lhs rhs count =>
    cases width <;> try (simp [roundInstruction] at converted)
    by_cases rotation : lhs = rhs ∧ count < 64
    · obtain ⟨rfl, bound⟩ := rotation
      simp only [roundInstruction, guard, true_and, if_pos bound, pure, Option.bind_some] at converted
      obtain ⟨output, encoded, _⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨d, rfl, _, _⟩ := register_location encoded
      simp only [Arm64.execInstWithSvc, Arm64.State.writeReg]
      exact unchanged_frame access (by simp) (by simp) (by simp) (by simp)
    · simp [roundInstruction, rotation, guard] at converted
  | logicalShift width op dst lhs rhs shift amount =>
    cases width <;> try (simp [roundInstruction] at converted)
    cases shift <;> try (simp [roundInstruction] at converted)
    cases amount <;> try (simp [roundInstruction] at converted)
    cases op <;> try (simp [roundInstruction] at converted)
    all_goals
      obtain ⟨a, ea, rest⟩ := Option.bind_eq_some_iff.mp converted
      obtain ⟨b, eb, tail⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨out, eo, _⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨d, rfl, _, _⟩ := register_location eo
      simp only [Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.State.writeReg, Arm64.evalLogical]
      exact unchanged_frame access (by simp) (by simp) (by simp) (by simp)
  | _ => simp [roundInstruction] at converted

end Crypto.Keccak256.ARM64
