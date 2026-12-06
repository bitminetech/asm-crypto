import Proofs.AES128GCMAD.X86Guard
import Proofs.AES128GCMAE.X86PayloadArgs
import Proofs.Poly1305.Composition

namespace Crypto.AES128GCMAD.X86_64

open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
open Crypto.AES128GCMAE.X86_64 (decodeChunk addRegisters add_registers_effect)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (immediate immediate_effect loadWord load_word_effect)

def xorTagWord (dst : GPR) (offset : Val) (len : Nat) : Instr :=
  ⟨.bin .xor .q (.reg dst) (.mem {base := some .rcx, index := some .r15, disp := offset}), len⟩

def combineTagWords : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rdx), 3⟩

def tagDifference : List Instr :=
  [loadWord .rcx .r12 8#64 5, addRegisters .rcx .r12, xorTagWord .rax 0#64 4,
    xorTagWord .rdx 8#64 5, combineTagWords, immediate .rax 3#64]

def tagBranch : Instr := ⟨.jcc .ne 49#64, 2⟩

set_option maxRecDepth 10000 in
theorem tag_layout :
    let program := decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions
    ([0x1cf, 0x1d4, 0x1d7, 0x1db, 0x1e0, 0x1e3, 0x1e8].map (instructionAt program)) =
      (tagDifference ++ [tagBranch]).map some := by
  decide +kernel

def ciphertextAddress (s : Cpu) : Val := s.regs.get .r12 + s.mem.readSize .q (s.regs.get .r12 + 8#64)

def tagDifferenceValue (s : Cpu) : Val :=
  let p := ciphertextAddress s + s.regs.get .r15
  (s.regs.get .rax ^^^ s.mem.readSize .q p) ||| (s.regs.get .rdx ^^^ s.mem.readSize .q (p + 8#64))

theorem xor_tag_word_effect (s : Cpu) (dst : GPR) (offset : Val) (len : Nat) (live : s.ms = none) :
    step (xorTagWord dst offset len) s =
      let value := s.regs.get dst ^^^ s.mem.readSize .q ((s.regs.get .rcx + s.regs.get .r15) + offset)
      {s with
        regs := s.regs.set dst value,
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := {s.oracle with cursor := s.oracle.cursor + 1}, rip := s.rip + BitVec.ofNat 64 len} := by
  unfold xorTagWord
  rw [step_xor_reg_op _ _ _ _ live rfl]
  simp [Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal,
    Value.trunc_q, Value.writeView_q]

theorem combine_tag_words_effect (s : Cpu) (live : s.ms = none) :
    step combineTagWords s =
      let value := s.regs.get .rax ||| s.regs.get .rdx
      {s with
        regs := s.regs.set .rax value,
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := {s.oracle with cursor := s.oracle.cursor + 1}, rip := s.rip + 3#64} := by
  unfold combineTagWords
  rw [step_or_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem tag_difference_effect (s : Cpu) (live : s.ms = none) :
    let out := execute tagDifference s
    out.rip = s.rip + 25#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rax = 3#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .rcx = ciphertextAddress s ∧ Cc.ne.eval out.flags = decide (tagDifferenceValue s ≠ 0#64) := by
  simp only [tagDifference, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [load_word_effect, add_registers_effect, xor_tag_word_effect, combine_tag_words_effect,
    immediate_effect, live, Value.trunc, Size.mask, ciphertextAddress, tagDifferenceValue, Cc.eval, Flags.logic,
    Flags.fromResult, Value.isZero, Regs.get_set_same, Regs.get_set_ne, Regs.set_set_same,
    BitVec.add_assoc, BitVec.add_comm]
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  constructor
  · bv_omega
  · apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Crypto.Poly1305.tag_compare_limbs, Bool.and_eq_true, decide_eq_true_eq]

theorem tag_gate_effect (s : Cpu) (live : s.ms = none) (destination : canonical (s.rip + 76#64) = true) :
    let tested := execute tagDifference s
    let out := step tagBranch tested
    out.rip = s.rip + (if tagDifferenceValue s = 0#64 then 27#64 else 76#64) ∧
    out.ms = none ∧ out.mem = s.mem ∧ out.regs.get .rax = 3#64 ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rcx = ciphertextAddress s := by
  let tested := execute tagDifference s
  obtain ⟨pc, ready, memory, status, stack, address, condition⟩ := tag_difference_effect s live
  change tested.rip = _ at pc
  change tested.ms = _ at ready
  change tested.mem = _ at memory
  change tested.regs.get .rax = _ at status
  change tested.regs.get .rsp = _ at stack
  change tested.regs.get .rcx = _ at address
  change Cc.ne.eval tested.flags = _ at condition
  change let out := step tagBranch tested
    out.rip = s.rip + (if tagDifferenceValue s = 0#64 then 27#64 else 76#64) ∧
      out.ms = none ∧ out.mem = s.mem ∧ out.regs.get .rax = 3#64 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rcx = ciphertextAddress s
  unfold tagBranch
  rw [step_jcc _ _ ready (by intro _; rw [pc, BitVec.add_assoc, BitVec.add_assoc]; exact destination)]
  dsimp only
  rw [pc, condition, ready, memory, status, stack, address]
  by_cases same : tagDifferenceValue s = 0#64 <;> simp [same, BitVec.add_assoc]

set_option maxRecDepth 9000 in
theorem tag_gate_kept (s : Cpu) (live : s.ms = none) (destination : canonical (s.rip + 76#64) = true)
    (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) (d : r ≠ .rdx) :
    (step tagBranch (execute tagDifference s)).regs.get r = s.regs.get r := by
  have tested := tag_difference_effect s live
  have jump : canonical ((execute tagDifference s).rip + 2#64 + 49#64) = true := by
    rw [tested.1, BitVec.add_assoc, BitVec.add_assoc]
    exact destination
  rw [tagBranch, step_jcc _ _ tested.2.1 (fun _ => jump)]
  split <;> simp (config := {decide := true}) only [tagDifference, execute, List.foldl_cons, List.foldl_nil,
    load_word_effect, add_registers_effect, xor_tag_word_effect, combine_tag_words_effect, immediate_effect, live,
    Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ c.symm, Regs.get_set_ne _ _ _ _ d.symm]

end Crypto.AES128GCMAD.X86_64
