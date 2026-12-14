import Proofs.AES128CTR.X86MixRotate
import Proofs.AES128CTR.X86BitsliceIO

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def mixIndexed (base : GPR) : Ea := {base := some base, index := some .rcx, scale := .s8}

def mixIndexedAddress (s : Cpu) (base : GPR) : Val := s.regs.get base + s.regs.get .rcx * 8#64

def mixReadIndexed (dst base : GPR) : Instr := ⟨.mov .q (.reg dst) (.mem (mixIndexed base)), 4⟩
def mixWriteIndexed (base src : GPR) : Instr := ⟨.mov .q (.mem (mixIndexed base)) (.reg src), 4⟩
def mixXorIndexed (base src : GPR) : Instr := ⟨.bin .xor .q (.mem (mixIndexed base)) (.reg src), 4⟩

theorem mix_read_indexed_effect (s : Cpu) (dst base : GPR) (live : s.ms = none) :
    step (mixReadIndexed dst base) s = {s with
      regs := s.regs.set dst (s.mem.readSize .q (mixIndexedAddress s base)), rip := s.rip + 4#64} := by
  rw [mixReadIndexed, step_mov_reg_mem .q _ _ live rfl]
  simp [mixIndexed, mixIndexedAddress, Ea.addr, Ea.offset, Scale.toVal, Value.writeView_q]

theorem mix_write_indexed_effect (s : Cpu) (base src : GPR) (live : s.ms = none) :
    step (mixWriteIndexed base src) s = {s with
      mem := s.mem.writeSize .q (mixIndexedAddress s base) (s.regs.get src), rip := s.rip + 4#64} := by
  rw [mixWriteIndexed, step_mov_mem_reg .q _ _ live rfl]
  simp [mixIndexed, mixIndexedAddress, Cpu.getReg, Ea.addr, Ea.offset, Scale.toVal, Value.trunc_q]

theorem mix_xor_indexed_effect (s : Cpu) (base src : GPR) (live : s.ms = none) :
    let out := step (mixXorIndexed base src) s
    out.mem = s.mem.writeSize .q (mixIndexedAddress s base)
      (s.mem.readSize .q (mixIndexedAddress s base) ^^^ s.regs.get src) ∧
    out.regs = s.regs ∧ out.ms = none ∧ out.rip = s.rip + 4#64 := by
  simp [mixXorIndexed, mixIndexed, mixIndexedAddress, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.writeMem, Ea.addr, Ea.offset, Scale.toVal,
    Cpu.setFlags, Cpu.setRip, Value.trunc_q, Cpu.undefBit]

def mixColumnGate (displacement : Val) : List Instr :=
  [⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩, ⟨.jcc .e displacement, 2⟩]

theorem mix_column_gate_effect (s : Cpu) (displacement : Val) (live : s.ms = none)
    (target : canonical (s.rip + (5#64 + displacement)) = true) :
    let out := execute (mixColumnGate displacement) s
    out.rip = s.rip + (if s.regs.get .rdx = 0#64 then 5#64 + displacement else 5#64) ∧
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [mixColumnGate, execute, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg .q .rdx .rdx live]
  have split : 3#64 + (2#64 + displacement) = 5#64 + displacement := (BitVec.add_assoc _ _ _).symm
  rw [step_jcc _ _ (by exact live) (fun _ => by simpa only [BitVec.add_assoc, split] using target)]
  by_cases zero : s.regs.get .rdx = 0#64 <;>
    simp [zero, Cpu.getReg, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
      Value.trunc_q, BitVec.add_assoc, live]

def mixLatch (displacement : Val) (branchLength : Nat) : List Instr :=
  [⟨.un .inc .d (.reg .rcx), 2⟩, ⟨.bin .cmp .d (.reg .rcx) (.imm 8#64), 3⟩,
    ⟨.jcc .b displacement, branchLength⟩]

private theorem mix_count (n : Fin 8) :
    let count := BitVec.ofNat 64 n.val
    let next := BitVec.ofNat 64 (n.val + 1)
    Value.trunc .d count = count ∧ Flags.addResult .d count 1#64 = next ∧
      Value.trunc .d next = next ∧ Flags.subCF .d next 8#64 = decide (n.val + 1 < 8) := by
  fin_cases n <;> decide +kernel

theorem mix_latch_effect (s : Cpu) (n : Fin 8) (displacement : Val) (branchLength : Nat)
    (live : s.ms = none) (count : s.regs.get .rcx = BitVec.ofNat 64 n.val)
    (target : canonical (s.rip + (5#64 + BitVec.ofNat 64 branchLength + displacement)) = true) :
    let out := execute (mixLatch displacement branchLength) s
    out.regs = s.regs.set .rcx (BitVec.ofNat 64 (n.val + 1)) ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + (5#64 + BitVec.ofNat 64 branchLength + if n.val + 1 < 8 then displacement else 0#64) := by
  let next := BitVec.ofNat 64 (n.val + 1)
  let advanced : Cpu := {s with
    regs := s.regs.set .rcx next
    flags := Flags.sub .d next 8#64 (Flags.inc .d (BitVec.ofNat 64 n.val) s.flags)
    rip := s.rip + 5#64}
  obtain ⟨width, increment, nextWidth, carry⟩ := mix_count n
  have before : execute ((mixLatch displacement branchLength).take 2) s = advanced := by
    change step ⟨.bin .cmp .d (.reg .rcx) (.imm 8#64), 3⟩
      (step ⟨.un .inc .d (.reg .rcx), 2⟩ s) = _
    rw [step_inc_reg _ _ live, step_cmp_reg_imm _ _ _ (by exact live)]
    have widthEight : Value.trunc .d 8#64 = 8#64 := rfl
    simp [Cpu.getReg, Value.writeView, count, width, increment, nextWidth, widthEight, advanced, next, BitVec.add_assoc]
  have after : execute (mixLatch displacement branchLength) s =
      step ⟨.jcc .b displacement, branchLength⟩ (execute ((mixLatch displacement branchLength).take 2) s) := rfl
  dsimp only
  rw [after, before, step_jcc _ _ (by exact live) (fun _ => by simpa only [advanced, BitVec.add_assoc] using target)]
  have condition : Cc.b.eval advanced.flags = decide (n.val + 1 < 8) := carry
  rw [condition]
  by_cases more : n.val + 1 < 8 <;> simp [more, advanced, next, live, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem mix_memory_bound :
    (mixInstructions.drop 1)[2]?.bind decodeChunk = some (mixReadIndexed .r8 .rdi) ∧
    (((mixInstructions.drop 1).drop 29).take 2).mapM decodeChunk = some (mixColumnGate 0x47#64) ∧
    (((mixInstructions.drop 1).drop 47).take 2).mapM decodeChunk = some [mixWriteIndexed .rsp .r10, mixWriteIndexed .rdi .r9] ∧
    (((mixInstructions.drop 1).drop 49).take 3).mapM decodeChunk = some (mixLatch (-0xcf#64) 6) ∧
    (((mixInstructions.drop 1).drop 52).take 2).mapM decodeChunk = some (mixColumnGate 0x66#64) ∧
    (((mixInstructions.drop 1).drop 74).take 5).mapM decodeChunk =
      some ([mixReadIndexed .rax .rsp, mixWriteIndexed .rdi .rax] ++ mixLatch (-15#64) 2) ∧
    (((mixInstructions.drop 1).drop 80).take 5).mapM decodeChunk =
      some ([mixReadIndexed .rax .rsi, mixXorIndexed .rdi .rax] ++ mixLatch (-15#64) 2) := by
  decide +kernel

end Crypto.AES128CTR.X86_64
