import Proofs.AES128CTR.X86CtrCipher
import Proofs.AES128CTR.X86Xor
import Proofs.ChaCha20.X86XorControl

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (CopyWidth execute below)

def ctrCopySetup : List Instr :=
  [⟨.mov .d (.reg .rcx) (.imm 64#64), 5⟩, ⟨.bin .cmp .q (.reg .r13) (.reg .rcx), 3⟩,
    ⟨.cmov .b .q .rcx (.reg .r13), 4⟩, ⟨.bin .sub .q (.reg .r13) (.reg .rcx), 3⟩,
    ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩]

def ctrCopyGuard : CopyWidth → List Instr
  | .word => [⟨.bin .cmp .q (.reg .rcx) (.imm 8#64), 4⟩, ⟨.jcc .b 30#64, 2⟩]
  | .byte => [⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩, ⟨.jcc .e (-148#64), 6⟩]

def ctrCopyLatch : CopyWidth → List Instr
  | .word =>
    [⟨.bin .add .q (.reg .rbp) (.imm 8#64), 4⟩, ⟨.bin .add .q (.reg .r12) (.imm 8#64), 4⟩,
      ⟨.bin .add .q (.reg .rdx) (.imm 8#64), 4⟩, ⟨.bin .sub .q (.reg .rcx) (.imm 8#64), 4⟩,
      ⟨.jmp (.rel (-36#64)), 2⟩]
  | .byte =>
    [⟨.un .inc .q (.reg .rbp), 3⟩, ⟨.un .inc .q (.reg .r12), 3⟩,
      ⟨.un .inc .q (.reg .rdx), 3⟩, ⟨.un .dec .q (.reg .rcx), 3⟩, ⟨.jmp (.rel (-34#64)), 2⟩]

theorem ctr_copy_control_bound :
    ((ctrXorInstructions.drop 41).take 5).mapM decodeChunk = some ctrCopySetup ∧
    ((ctrXorInstructions.drop 46).take 2).mapM decodeChunk = some (ctrCopyGuard .word) ∧
    ((ctrXorInstructions.drop 56).take 2).mapM decodeChunk = some (ctrCopyGuard .byte) ∧
    ((ctrXorInstructions.drop 51).take 5).mapM decodeChunk = some (ctrCopyLatch .word) ∧
    ((ctrXorInstructions.drop 61).take 5).mapM decodeChunk = some (ctrCopyLatch .byte) := by
  decide +kernel

def ctrChunkSize (s : Cpu) : Nat := min 64 (s.regs.get .r13).toNat

private theorem chunk_size_word (s : Cpu) :
    (if (s.regs.get .r13).toNat < 64 then s.regs.get .r13 else 64#64) = BitVec.ofNat 64 (ctrChunkSize s) := by
  unfold ctrChunkSize
  by_cases short : (s.regs.get .r13).toNat < 64
  · simp [short, Nat.min_eq_right (Nat.le_of_lt short)]
  · simp [short, Nat.min_eq_left (Nat.le_of_not_gt short)]

private theorem select_chunk_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.cmov .b .q .rcx (.reg .r13), 4⟩ s = {s with
      regs := s.regs.set .rcx (if s.flags.cf then s.regs.get .r13 else s.regs.get .rcx)
      rip := s.rip + 4#64} := by
  simp [X86.step, Cpu.stopped, live, Cc.eval, Cpu.setReg, Cpu.getReg, Cpu.setRip,
    Cpu.readOperand, Value.writeView_q]

private theorem clear_stream_index (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s
    out.regs = s.regs.set .rdx 0#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 2#64 := by
  rw [step_xor_reg_op .d .rdx false (.reg .rdx) live rfl]
  simp [Cpu.getReg, Cpu.readOperand, Value.writeView, Value.trunc, BitVec.xor_self, live]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem ctr_copy_setup_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x82) :
    let out := execute ctrCopySetup s
    let size := BitVec.ofNat 64 (ctrChunkSize s)
    out.regs = ((s.regs.set .rcx size).set .r13 (s.regs.get .r13 - size)).set .rdx 0#64 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = ctrXorPC base 0x93 := by
  let loaded := step ⟨.mov .d (.reg .rcx) (.imm 64#64), 5⟩ s
  let tested := step ⟨.bin .cmp .q (.reg .r13) (.reg .rcx), 3⟩ loaded
  let selected := step ⟨.cmov .b .q .rcx (.reg .r13), 4⟩ tested
  let reduced := step ⟨.bin .sub .q (.reg .r13) (.reg .rcx), 3⟩ selected
  have limit : loaded = {s with regs := s.regs.set .rcx 64#64, rip := s.rip + 5#64} := by
    change step ⟨.mov .d (.reg .rcx) (.imm 64#64), 5⟩ s = _
    rw [step_mov_reg_imm _ _ _ live]
    rfl
  have cmp : tested = {s with
      regs := s.regs.set .rcx 64#64
      rip := s.rip + 8#64
      flags := Flags.sub .q (s.regs.get .r13) 64#64 s.flags} := by
    have active : loaded.ms = none := (congrArg Cpu.ms limit).trans live
    change step ⟨.bin .cmp .q (.reg .r13) (.reg .rcx), 3⟩ loaded = _
    rw [step_cmp_reg_reg _ _ _ active, limit]
    simp (config := {decide := true}) [Cpu.getReg, Value.trunc_q, BitVec.add_assoc]
  have choose : selected = {tested with
      regs := s.regs.set .rcx (BitVec.ofNat 64 (ctrChunkSize s))
      rip := s.rip + 12#64} := by
    have active : tested.ms = none := (congrArg Cpu.ms cmp).trans live
    change step ⟨.cmov .b .q .rcx (.reg .r13), 4⟩ tested = _
    rw [select_chunk_effect _ active, cmp]
    have carry : (Flags.sub .q (s.regs.get .r13) 64#64 s.flags).cf = decide ((s.regs.get .r13).toNat < 64) :=
      below (s.regs.get .r13) 64#64 s.flags
    simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, carry, chunk_size_word,
      BitVec.add_assoc]
  let size := BitVec.ofNat 64 (ctrChunkSize s)
  have subtract : reduced = {selected with
      regs := (s.regs.set .rcx size).set .r13 (s.regs.get .r13 - size)
      flags := Flags.sub .q (s.regs.get .r13) size selected.flags
      rip := s.rip + 15#64} := by
    have active : selected.ms = none := (congrArg Cpu.ms choose).trans ((congrArg Cpu.ms cmp).trans live)
    change step ⟨.bin .sub .q (.reg .r13) (.reg .rcx), 3⟩ selected = _
    rw [step_sub_reg_reg _ _ _ active, choose]
    simp (config := {decide := true}) [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.subResult,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, size]
  have active : reduced.ms = none :=
    (congrArg Cpu.ms subtract).trans ((congrArg Cpu.ms choose).trans ((congrArg Cpu.ms cmp).trans live))
  obtain ⟨regs, mem, running, cursor⟩ := clear_stream_index reduced active
  let out := step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ reduced
  change out.regs = _ ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = ctrXorPC base 0x93
  refine ⟨?_, ?_, running, ?_⟩
  · rw [regs, subtract]
  · rw [mem, subtract, choose, cmp]
  · rw [cursor, subtract]
    change s.rip + 15#64 + 2#64 = _
    rw [pc, ctr_pc_plus, ctr_pc_plus]

def ctrCopyGuardOffset : CopyWidth → Nat
  | .word => 0x93
  | .byte => 0xb7

def ctrCopyBodyOffset : CopyWidth → Nat
  | .word => 0x99
  | .byte => 0xc0

def ctrCopyExitOffset : CopyWidth → Nat
  | .word => 0xb7
  | .byte => 0x2c

def ctrCopyLatchOffset : CopyWidth → Nat
  | .word => 0xa5
  | .byte => 0xcb

private theorem ctr_pc_back (base : Val) (offset delta : Nat) (inside : delta ≤ offset) :
    ctrXorPC base offset + (-BitVec.ofNat 64 delta) = ctrXorPC base (offset - delta) := by
  have advance := ctr_pc_plus base (offset - delta) delta
  rw [Nat.sub_add_cancel inside] at advance
  rw [← BitVec.sub_eq_add_neg, ← advance, BitVec.add_sub_cancel]

private theorem copy_word_guard (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x93)
    (dest : canonical (ctrXorPC base 0xb7) = true) :
    let out := execute (ctrCopyGuard .word) s
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = ctrXorPC base (if (s.regs.get .rcx).toNat < 8 then 0xb7 else 0x99) := by
  let tested := step ⟨.bin .cmp .q (.reg .rcx) (.imm 8#64), 4⟩ s
  have effect : tested = {s with flags := Flags.sub .q (s.regs.get .rcx) 8#64 s.flags, rip := s.rip + 4#64} := by
    change step ⟨.bin .cmp .q (.reg .rcx) (.imm 8#64), 4⟩ s = _
    rw [step_cmp_reg_imm _ _ _ live]
    simp [Cpu.getReg, Value.trunc_q]
  have branch : Cc.b.eval tested.flags = decide ((s.regs.get .rcx).toNat < 8) := by
    rw [effect]
    exact below (s.regs.get .rcx) 8#64 s.flags
  have next : tested.rip + 2#64 = ctrXorPC base 0x99 := by
    rw [effect]
    change s.rip + 4#64 + 2#64 = _
    rw [pc, ctr_pc_plus, ctr_pc_plus]
  have jump : tested.rip + 2#64 + 30#64 = ctrXorPC base 0xb7 := by
    rw [next, ctr_pc_plus]
  have active : tested.ms = none := (congrArg Cpu.ms effect).trans live
  have regs := congrArg Cpu.regs effect
  have mem := congrArg Cpu.mem effect
  let out := step ⟨.jcc .b 30#64, 2⟩ tested
  change out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = ctrXorPC base (if (s.regs.get .rcx).toNat < 8 then 0xb7 else 0x99)
  dsimp only [out]
  rw [step_jcc _ _ active (fun _ => by rwa [jump]), branch]
  refine ⟨regs, mem, active, ?_⟩
  change (if decide ((s.regs.get .rcx).toNat < 8) then tested.rip + 2#64 + 30#64 else tested.rip + 2#64) = _
  by_cases short : (s.regs.get .rcx).toNat < 8
  · simpa only [short, decide_true, if_true] using jump
  · simpa only [short, decide_false, if_false] using next

private theorem copy_byte_guard (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = ctrXorPC base 0xb7)
    (dest : canonical (ctrXorPC base 0x2c) = true) :
    let out := execute (ctrCopyGuard .byte) s
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = ctrXorPC base (if (s.regs.get .rcx).toNat < 1 then 0x2c else 0xc0) := by
  simp only [ctrCopyGuard, execute, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg .q .rcx .rcx live]
  have next : s.rip + 3#64 + 6#64 = ctrXorPC base 0xc0 := by rw [pc, ctr_pc_plus, ctr_pc_plus]
  have back : ctrXorPC base 0xc0 + (-148#64) = ctrXorPC base 0x2c := ctr_pc_back base 0xc0 148 (by decide)
  rw [step_jcc _ _ (by exact live) (fun _ => by rwa [next, back])]
  have zero : s.regs.get .rcx = 0#64 ↔ (s.regs.get .rcx).toNat < 1 := by
    constructor
    · intro h
      simp [h]
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg, Value.trunc_q, live, next, zero]
  split
  · exact back
  · rfl

theorem ctr_copy_guard_effect (base : Val) (w : CopyWidth) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base (ctrCopyGuardOffset w)) (dest : canonical (ctrXorPC base (ctrCopyExitOffset w)) = true) :
    let out := execute (ctrCopyGuard w) s
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = ctrXorPC base (if (s.regs.get .rcx).toNat < w.bytes then ctrCopyExitOffset w else ctrCopyBodyOffset w) := by
  cases w
  · exact copy_word_guard base s live pc dest
  · exact copy_byte_guard base s live pc dest

private theorem qadd (s : Cpu) (r : GPR) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg r) (.imm 8#64), 4⟩ s = {s with
      regs := s.regs.set r (s.regs.get r + 8#64)
      flags := Flags.add .q (s.regs.get r) 8#64 s.flags
      rip := s.rip + 4#64} := by
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl]
  simp [Crypto.Poly1305.addWord_add, Cpu.readOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView_q]

private theorem ctr_copy_latch_prefix (w : CopyWidth) (s : Cpu) (live : s.ms = none) :
    let out := execute ((ctrCopyLatch w).take 4) s
    let bytes := BitVec.ofNat 64 w.bytes
    out.regs = ((((s.regs.set .rbp (s.regs.get .rbp + bytes)).set .r12 (s.regs.get .r12 + bytes)).set
      .rdx (s.regs.get .rdx + bytes)).set .rcx (s.regs.get .rcx - bytes)) ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + (if w = .word then 16#64 else 12#64) := by
  cases w
  · simp only [ctrCopyLatch, execute, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
    rw [qadd _ .rbp live]
    rw [qadd _ .r12 (by exact live)]
    rw [qadd _ .rdx (by exact live)]
    rw [step_sub_reg_imm _ _ _ (by exact live)]
    simp (config := {decide := true}) [CopyWidth.bytes, Cpu.getReg, Value.trunc_q, Value.writeView_q,
      Flags.subResult, BitVec.add_assoc, live]
  · simp only [ctrCopyLatch, execute, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
    rw [step_inc_reg _ .rbp live]
    rw [step_inc_reg _ .r12 (by exact live)]
    rw [step_inc_reg _ .rdx (by exact live)]
    rw [step_dec_reg _ _ (by exact live)]
    simp (config := {decide := true}) [CopyWidth.bytes, Cpu.getReg, Value.trunc_q, Value.writeView_q,
      Flags.addResult, Flags.subResult, BitVec.add_assoc, live]

private def copyBack : CopyWidth → Val
  | .word => -36#64
  | .byte => -34#64

private theorem copy_latch_split (w : CopyWidth) (s : Cpu) :
    execute (ctrCopyLatch w) s = step ⟨.jmp (.rel (copyBack w)), 2⟩ (execute ((ctrCopyLatch w).take 4) s) := by
  cases w <;> rfl

theorem ctr_copy_latch_effect (base : Val) (w : CopyWidth) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base (ctrCopyLatchOffset w)) (dest : canonical (ctrXorPC base (ctrCopyGuardOffset w)) = true) :
    let out := execute (ctrCopyLatch w) s
    let bytes := BitVec.ofNat 64 w.bytes
    out.regs = ((((s.regs.set .rbp (s.regs.get .rbp + bytes)).set .r12 (s.regs.get .r12 + bytes)).set
      .rdx (s.regs.get .rdx + bytes)).set .rcx (s.regs.get .rcx - bytes)) ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = ctrXorPC base (ctrCopyGuardOffset w) := by
  let ready := execute ((ctrCopyLatch w).take 4) s
  obtain ⟨regs, mem, active, cursor⟩ := ctr_copy_latch_prefix w s live
  have target : ready.rip + 2#64 + copyBack w = ctrXorPC base (ctrCopyGuardOffset w) := by
    rw [show ready.rip = _ from cursor, pc]
    cases w
    · change ctrXorPC base 0xa5 + 16#64 + 2#64 + (-36#64) = ctrXorPC base 0x93
      rw [ctr_pc_plus, ctr_pc_plus]
      exact ctr_pc_back base 0xb7 36 (by decide)
    · change ctrXorPC base 0xcb + 12#64 + 2#64 + (-34#64) = ctrXorPC base 0xb7
      rw [ctr_pc_plus, ctr_pc_plus]
      exact ctr_pc_back base 0xd9 34 (by decide)
  dsimp only
  rw [copy_latch_split, step_jmp_rel _ active (by rwa [target])]
  exact ⟨regs, mem, active, target⟩

end Crypto.AES128CTR.X86_64
