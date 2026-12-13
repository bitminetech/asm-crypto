import Proofs.Poly1305.X86AeadMacArgs
import Proofs.Poly1305.AeadState

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64 savedReg dataAccesses operandAccess)

def tagAddress (s : Cpu) : Word :=
  s.mem.readSize .q (s.regs.get .rsp + 160#64) + s.regs.get .r15

def localTag (s : Cpu) : Word := s.regs.get .rsp + 144#64

def tagMismatch (s : Cpu) : Word :=
  (s.mem.readSize .q (localTag s) ^^^ s.mem.readSize .q (tagAddress s)) |||
  (s.mem.readSize .q (localTag s + 8#64) ^^^ s.mem.readSize .q (tagAddress s + 8#64))

theorem tag_mismatch_zero (s : Cpu) :
    tagMismatch s = 0#64 ↔
      Crypto.ChaCha20.readBytes (byteView s.mem) (localTag s) 16 =
        Crypto.ChaCha20.readBytes (byteView s.mem) (tagAddress s) 16 := by
  simp only [tagMismatch, byteView_read64, tag_compare_bytes]

private theorem tag_mismatch_decide (a b c d : Word) :
    (((a ^^^ c) ||| (b ^^^ d)) == 0#64) = (decide (a = c) && decide (b = d)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, tag_compare_limbs, Bool.and_eq_true, decide_eq_true_eq]

private theorem xor_memory_effect (s : Cpu) (dst base : GPR) (offset : Word) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .xor .q (.reg dst) (.mem (fromReg base offset)), len⟩ s =
      let value := s.regs.get dst ^^^ s.mem.readSize .q (s.regs.get base + offset)
      { s with
        regs := s.regs.set dst value
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + BitVec.ofNat 64 len } := by
  rw [step_xor_reg_op _ _ _ _ live rfl]
  simp [Cpu.getReg, Cpu.readOperand, Cpu.readMem, fromReg, Ea.addr, Ea.offset,
    Value.trunc_q, Value.writeView_q, BitVec.add_comm]

private theorem or_word_effect (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg dst) (.reg src), len⟩ s =
      let value := s.regs.get dst ||| s.regs.get src
      { s with
        regs := s.regs.set dst value
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + BitVec.ofNat 64 len } := by
  rw [step_or_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]

def verifyTagPrefix : List Instr := verifyTag.take 8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem verify_tag_prefix_effect (s : Cpu) (live : s.ms = none) :
    let out := execute verifyTagPrefix s
    out.rip = s.rip + 42#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rax = 6#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    Cc.ne.eval out.flags = decide (tagMismatch s ≠ 0#64) := by
  simp only [verifyTagPrefix, verifyTag, List.take_succ_cons, List.take_zero, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [load_word_effect, add_reg_effect, xor_memory_effect, or_word_effect,
    immediate_effect, live, Value.trunc, Size.mask, tagAddress, localTag, tagMismatch, Cc.eval, Flags.logic,
    Flags.fromResult, Value.isZero, Regs.get_set_same, Regs.get_set_ne, Regs.set_set_same, BitVec.add_assoc]
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  exact tag_mismatch_decide _ _ _ _

set_option maxHeartbeats 4800000 in
theorem verify_tag_effect (s : Cpu) (live : s.ms = none) (destination : canonical (s.rip + 119#64) = true) :
    let out := execute verifyTag s
    out.rip = s.rip + (if tagMismatch s = 0#64 then 44#64 else 119#64) ∧
    out.ms = none ∧ out.mem = s.mem ∧ out.regs.get .rax = 6#64 ∧
    out.regs.get .rsp = s.regs.get .rsp := by
  have folded : verifyTag = verifyTagPrefix ++ [⟨.jcc .ne 75#64, 2⟩] := by decide
  rw [folded, execute_append]
  let tested := execute verifyTagPrefix s
  obtain ⟨pc, ready, memory, status, stack, c⟩ := verify_tag_prefix_effect s live
  change tested.rip = _ at pc
  change let out := X86.step ⟨.jcc .ne 75#64, 2⟩ tested
    out.rip = s.rip + (if tagMismatch s = 0#64 then 44#64 else 119#64) ∧
      out.ms = none ∧ out.mem = s.mem ∧ out.regs.get .rax = 6#64 ∧ out.regs.get .rsp = s.regs.get .rsp
  rw [step_jcc _ _ ready (by intro _; rw [pc, BitVec.add_assoc, BitVec.add_assoc]; exact destination)]
  change tested.ms = none at ready
  change tested.mem = s.mem at memory
  change tested.regs.get .rax = _ at status
  change tested.regs.get .rsp = _ at stack
  change Cc.ne.eval tested.flags = _ at c
  dsimp only
  rw [pc, c, ready, memory, status, stack]
  by_cases same : tagMismatch s = 0#64 <;> simp [same, BitVec.add_assoc]

private theorem seal_target_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rcx {base := some .r14, index := some .r15, disp := 24#64}, 5⟩ s =
      {s with regs := s.regs.set .rcx (s.regs.get .r14 + 24#64 + s.regs.get .r15), rip := s.rip + 5#64} := by
  rw [step_lea _ _ _ live]
  · simp [Ea.offset, Value.writeView_q, Scale.toVal]
    ac_rfl
  · rfl

set_option maxHeartbeats 5500000 in
theorem seal_output_effect (s : Cpu) (live : s.ms = none) :
    let out := execute sealOutput s
    let destination := s.regs.get .r14
    let tag := destination + 24#64 + s.regs.get .r15
    out.rip = s.rip + 49#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rax = 0#64 ∧
    out.mem =
      ((((s.mem.writeSize .q tag (s.mem.readSize .q (localTag s))).writeSize .q (tag + 8#64)
        ((s.mem.writeSize .q tag (s.mem.readSize .q (localTag s))).readSize .q (localTag s + 8#64))).writeSize .q
        (destination + 8#64) 24#64).writeSize .q (destination + 16#64) (s.regs.get .r15 + 16#64)) := by
  simp only [sealOutput, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [seal_target_effect, load_word_effect, save_word_effect,
    store_immediate_effect, immediate_effect, lea_word_effect, localTag, live, Value.trunc, Size.mask,
    Regs.get_set_same, Regs.get_set_ne, Regs.set_set_same, BitVec.add_assoc]
  all_goals rfl

theorem open_output_effect (s : Cpu) (live : s.ms = none) :
    let out := execute openOutput s
    let destination := s.regs.get .r14
    out.rip = s.rip + 17#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rax = 0#64 ∧
    out.mem = (s.mem.writeSize .q (destination + 8#64) 24#64).writeSize .q
        (destination + 16#64) (s.regs.get .r15) := by
  simp only [openOutput, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [store_immediate_effect, save_word_effect, immediate_effect,
    live, Value.trunc, Size.mask, Regs.get_set_ne, BitVec.add_assoc]

private theorem xor_memory_accesses (s : Cpu) (dst base : GPR) (offset : Word) (len : Nat) :
    localAccesses s ⟨.bin .xor .q (.reg dst) (.mem (fromReg base offset)), len⟩ =
      some [readWord (s.regs.get base + offset)] := by
  simp [localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
    fromReg, Ea.addr, Ea.offset, readWord]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem verify_tag_accesses (s : Cpu) (live : s.ms = none) :
    dataEvents verifyTag s = some [readWord (s.regs.get .rsp + 160#64), readWord (localTag s),
      readWord (tagAddress s), readWord (localTag s + 8#64), readWord (tagAddress s + 8#64)] := by
  have noOr : ∀ x : Cpu, localAccesses x ⟨.bin .or .q (.reg .rax) (.reg .rdx), 3⟩ = some [] := by intro; rfl
  have noBranch : ∀ x : Cpu, localAccesses x ⟨.jcc .ne 75#64, 2⟩ = some [] := by intro; rfl
  simp only [verifyTag, dataEvents, load_word_accesses, add_reg_accesses, xor_memory_accesses, noOr, noBranch,
    immediate_accesses, Option.bind_some, Option.map_some, List.nil_append, List.append_nil, List.cons_append]
  simp (config := {decide := true}) [load_word_effect, add_reg_effect, xor_memory_effect, or_word_effect,
    immediate_effect, live, Regs.get_set_same, Regs.get_set_ne, tagAddress, localTag, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem verify_tag_saved (s : Cpu) (live : s.ms = none) (destination : canonical (s.rip + 119#64) = true)
    (i : Fin 6) : (execute verifyTag s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have folded : verifyTag = verifyTagPrefix ++ [⟨.jcc .ne 75#64, 2⟩] := by decide
  rw [folded, execute_append]
  let tested := execute verifyTagPrefix s
  obtain ⟨pc, wake, _, _, _, _⟩ := verify_tag_prefix_effect s live
  have checked : ∀ i : Fin 6, GPR.rax ≠ savedReg i ∧ GPR.rcx ≠ savedReg i ∧ GPR.rdx ≠ savedReg i := by decide
  obtain ⟨a, c, d⟩ := checked i
  have keep : tested.regs.get (savedReg i) = s.regs.get (savedReg i) := by
    change (execute verifyTagPrefix s).regs.get _ = _
    simp only [verifyTagPrefix, verifyTag, List.take_succ_cons, List.take_zero, execute, List.foldl_cons, List.foldl_nil]
    simp (config := {decide := true}) [load_word_effect, add_reg_effect, xor_memory_effect, or_word_effect,
      immediate_effect, live, Regs.get_set_ne, a, c, d]
  change (X86.step ⟨.jcc .ne 75#64, 2⟩ tested).regs.get _ = _
  rw [step_jcc _ _ wake (by intro _; rw [pc, BitVec.add_assoc, BitVec.add_assoc]; exact destination)]
  exact keep

private theorem immediate_store_accesses (s : Cpu) (base : GPR) (offset imm : Word) (len : Nat) :
    localAccesses s (storeImmediate base offset imm len) = some [writeWord (s.regs.get base + offset)] := by
  simp [storeImmediate, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
    fromReg, Ea.addr, Ea.offset, writeWord]

theorem open_output_accesses (s : Cpu) (live : s.ms = none) :
    dataEvents openOutput s = some [writeWord (s.regs.get .r14 + 8#64), writeWord (s.regs.get .r14 + 16#64)] := by
  simp only [openOutput, dataEvents, immediate_store_accesses, save_word_accesses, immediate_accesses,
    Option.bind_some, Option.map_some, List.nil_append, List.append_nil, List.cons_append]
  simp [store_immediate_effect, live]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem seal_output_accesses (s : Cpu) (live : s.ms = none) :
    let tag := s.regs.get .r14 + 24#64 + s.regs.get .r15
    dataEvents sealOutput s = some [readWord (localTag s), writeWord tag, readWord (localTag s + 8#64),
      writeWord (tag + 8#64), writeWord (s.regs.get .r14 + 8#64), writeWord (s.regs.get .r14 + 16#64)] := by
  have noTarget : ∀ x : Cpu,
      localAccesses x ⟨.lea .q .rcx {base := some .r14, index := some .r15, disp := 24#64}, 5⟩ = some [] := by intro; rfl
  simp only [sealOutput, dataEvents, noTarget, load_word_accesses, save_word_accesses, immediate_store_accesses,
    lea_word_accesses, immediate_accesses, Option.bind_some, Option.map_some, List.nil_append, List.append_nil, List.cons_append]
  simp (config := {decide := true}) [seal_target_effect, load_word_effect, save_word_effect, store_immediate_effect,
    lea_word_effect, live, Regs.get_set_same, Regs.get_set_ne, localTag, BitVec.add_assoc]


end Crypto.Poly1305.X86_64
