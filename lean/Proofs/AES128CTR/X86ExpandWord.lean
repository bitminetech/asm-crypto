import Proofs.AES128CTR.X86ExpandEntry

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

private def indexed (off : Val) : Ea :=
  {base := some .rsp, index := some .r12, scale := .s4, disp := off}

def expandWordAddress (s : Cpu) (off : Val) : Val :=
  s.regs.get .rsp + s.regs.get .r12 * 4#64 + off

def expandPrev : Instr := ⟨.mov .d (.reg .r14) (.mem (indexed (-4#64))), 5⟩
def expandTest : Instr := ⟨.bin .test .q (.reg .r12) (.imm 3#64), 7⟩
def expandSkip : Instr := ⟨.jcc .ne 0xb4#64, 6⟩
def expandRotate : Instr := ⟨.rot .ror .d (.reg .r14) (.imm8 8#8), 4⟩
def expandXor : Instr := ⟨.bin .xor .d (.reg .r14) (.mem (indexed (-16#64))), 5⟩
def expandStore : Instr := ⟨.mov .d (.mem (indexed 0#64)) (.reg .r14), 4⟩
def expandWordLatch : List Instr :=
  [⟨.un .inc .q (.reg .r12), 3⟩, ⟨.bin .cmp .q (.reg .r12) (.imm 44#64), 4⟩, ⟨.jcc .b (-220#64), 6⟩]

theorem expand_word_code_bound :
    ((expandInstructions.drop 15).take 4).mapM decodeChunk = some [expandPrev, expandTest, expandSkip, expandRotate] ∧
    ((expandInstructions.drop 40).take 5).mapM decodeChunk = some ([expandXor, expandStore] ++ expandWordLatch) := by
  decide +kernel

theorem expand_prev_effect (s : Cpu) (live : s.ms = none) :
    step expandPrev s = {s with
      regs := s.regs.set .r14 (Value.trunc .d (s.mem.readSize .d (expandWordAddress s (-4#64))))
      rip := s.rip + 5#64} := by
  rw [expandPrev, step_mov_reg_mem _ _ _ live rfl]
  simp [indexed, expandWordAddress, Ea.addr, Ea.offset, Scale.toVal, Value.writeView]

private theorem expand_xor_effect (s : Cpu) (live : s.ms = none) :
    let word := Value.trunc .d (Value.trunc .d (s.regs.get .r14) ^^^
      s.mem.readSize .d (expandWordAddress s (-16#64)))
    step expandXor s = {s with
      regs := s.regs.set .r14 word
      flags := Flags.logic .d word (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 5#64} := by
  dsimp only
  rw [expandXor, step_xor_reg_op _ _ _ _ live rfl]
  simp [Cpu.readOperand, Cpu.readMem, Cpu.getReg, indexed, expandWordAddress, Ea.addr, Ea.offset, Scale.toVal,
    Value.writeView, Value.trunc, Size.mask, BitVec.and_assoc]

private theorem expand_store_effect (s : Cpu) (live : s.ms = none) :
    step expandStore s = {s with
      mem := s.mem.writeSize .d (expandWordAddress s 0#64) (Value.trunc .d (s.regs.get .r14))
      rip := s.rip + 4#64} := by
  rw [expandStore, step_mov_mem_reg _ _ _ live rfl]
  simp [Cpu.getReg, indexed, expandWordAddress, Ea.addr, Ea.offset, Scale.toVal, Value.trunc, Size.mask]

theorem expand_append_effect (s : Cpu) (live : s.ms = none) :
    let out := execute [expandXor, expandStore] s
    out.mem = s.mem.writeSize .d (expandWordAddress s 0#64)
      (Value.trunc .d (Value.trunc .d (Value.trunc .d (s.regs.get .r14) ^^^
        s.mem.readSize .d (expandWordAddress s (-16#64))))) ∧
    (∀ r, r ≠ .r14 → out.regs.get r = s.regs.get r) ∧ out.rip = s.rip + 9#64 ∧ out.ms = none := by
  simp only [execute, List.foldl_cons, List.foldl_nil, expand_xor_effect s live]
  rw [expand_store_effect _ (by exact live)]
  simp (config := {decide := true}) only [expandWordAddress, Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, BitVec.reduceAdd, live, and_true, true_and]
  intro r keep
  exact Regs.get_set_ne _ _ _ _ keep.symm

private theorem expand_count_next (n : Fin 40) :
    Flags.addResult .q (BitVec.ofNat 64 (n.val + 4)) 1#64 = BitVec.ofNat 64 (n.val + 5) := by
  fin_cases n <;> decide +kernel

private theorem expand_continue (n : Fin 40) (flags : Flags) :
    Cc.b.eval (Flags.sub .q (BitVec.ofNat 64 (n.val + 5)) 44#64 flags) = decide (n.val + 1 < 40) := by
  fin_cases n <;> simp [Cc.eval, Flags.sub, Flags.subResult, Flags.subCF, Flags.fromResult, Value.trunc_q, Value.uval]

theorem expand_word_latch_effect (base : Val) (s : Cpu) (n : Fin 40) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 (n.val + 4))
    (pc : s.rip = expandPC base 0x103) (loop : canonical (expandPC base 0x34) = true) :
    let out := execute expandWordLatch s
    out.regs = s.regs.set .r12 (BitVec.ofNat 64 (n.val + 5)) ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = expandPC base (if n.val + 1 < 40 then 0x34 else 0x110) := by
  let i := BitVec.ofNat 64 (n.val + 4)
  let next := BitVec.ofNat 64 (n.val + 5)
  let tested : Cpu := {s with
    regs := s.regs.set .r12 next
    flags := Flags.sub .q next 44#64 (Flags.inc .q i s.flags)
    rip := s.rip + 7#64}
  have test : execute (expandWordLatch.take 2) s = tested := by
    change step ⟨.bin .cmp .q (.reg .r12) (.imm 44#64), 4⟩ (step ⟨.un .inc .q (.reg .r12), 3⟩ s) = _
    rw [step_inc_reg _ _ live, step_cmp_reg_imm _ _ _ (by exact live)]
    simp [Cpu.getReg, Value.writeView_q, Value.trunc_q, index, expand_count_next, i, next, tested, BitVec.add_assoc]
  have jump : tested.rip + 6#64 + (-220#64) = expandPC base 0x34 := by
    change s.rip + 7#64 + 6#64 + (-220#64) = _
    rw [pc, expandPC, expandPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have fall : tested.rip + 6#64 = expandPC base 0x110 := by
    change s.rip + 7#64 + 6#64 = _
    rw [pc, expandPC, expandPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  dsimp only
  have code : execute expandWordLatch s =
      step ⟨.jcc .b (-220#64), 6⟩ (execute (expandWordLatch.take 2) s) := rfl
  rw [code, test, step_jcc _ _ (show tested.ms = none from live) (fun _ => by rw [jump]; exact loop)]
  rw [show Cc.b.eval tested.flags = decide (n.val + 1 < 40) from expand_continue n _]
  by_cases again : n.val + 1 < 40
  · simp only [again, decide_true, if_true]
    exact ⟨rfl, rfl, live, jump⟩
  · simp [again, fall, tested, next, live]

end Crypto.AES128CTR.X86_64
