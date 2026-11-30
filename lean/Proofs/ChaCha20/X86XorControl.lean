import Proofs.ChaCha20.X86XorStep

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (q_trunc)

def streamLength (s : Cpu) : Nat := (s.regs.get .r15).toNat

private theorem not_stopped {s : Cpu} (h : s.ms = none) : s.stopped = false := by
  simp [Cpu.stopped, h]

private theorem live_ms {s : Cpu} (h : s.stopped = false) : s.ms = none :=
  Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)

theorem below (a b : Val) (flags : Flags) :
    Cc.b.eval (Flags.sub .q a b flags) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, q_trunc]

def CopyWidth.limit (w : CopyWidth) (s : Cpu) : Val :=
  match w with
  | .word => 64#64
  | .byte => s.regs.get .r15

def CopyWidth.after (w : CopyWidth) : Val :=
  match w with
  | .word => 10#64
  | .byte => 8#64

def copyIndex (s : Cpu) : Val := s.regs.get .rcx

structure CopyControl (w : CopyWidth) (s t : Cpu) : Prop where
  mem : t.mem = s.mem
  live : t.stopped = false
  index : copyIndex t = copyIndex s + BitVec.ofNat 64 w.bytes
  preserved : ∀ r, r ≠ .rcx → t.regs.get r = s.regs.get r
  pc : t.rip = if (copyIndex t).toNat < (w.limit s).toNat then s.rip - 13#64 else s.rip + w.after

private theorem control_summary (w : CopyWidth) (s mid : Cpu) (delta : Val) (live : mid.ms = none)
    (atTest : mid.rip = s.rip + w.after - 2#64)
    (index : mid.regs = s.regs.set .rcx (copyIndex s + BitVec.ofNat 64 w.bytes))
    (flags : Cc.b.eval mid.flags = decide ((copyIndex mid).toNat < (w.limit s).toNat))
    (mem : mid.mem = s.mem) (destination : mid.rip + 2#64 + delta = s.rip - 13#64)
    (branchAddress : canonical (s.rip - 13#64) = true) :
    CopyControl w s (step ⟨.jcc .b delta, 2⟩ mid) := by
  rw [step_jcc _ _ live (by intro _; rw [destination]; exact branchAddress)]
  refine ⟨mem, not_stopped live, ?_, ?_, ?_⟩
  · change mid.regs.get .rcx = _
    rw [index, Regs.get_set_same]
  · intro r hr
    change mid.regs.get r = _
    rw [index, Regs.get_set_ne _ _ _ _ hr.symm]
  · change (if Cc.b.eval mid.flags then mid.rip + 2#64 + delta else mid.rip + 2#64) =
      if (copyIndex mid).toNat < (w.limit s).toNat then s.rip - 13#64 else s.rip + w.after
    rw [flags, destination, atTest, BitVec.sub_add_cancel]
    split <;> simp_all

set_option maxHeartbeats 1200000 in
theorem copy_control (w : CopyWidth) (s : Cpu) (live : s.stopped = false)
    (branchAddress : canonical (s.rip - 13#64) = true) :
    CopyControl w s (execute w.control s) := by
  have ms := live_ms live
  cases w
  · let add : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 8#64), 4⟩
    let mid := step add s
    let test : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 64#64), 4⟩
    let ready := step test mid
    have move : mid = {s with
        regs := s.regs.set .rcx (copyIndex s + 8#64)
        flags := Flags.add .q (copyIndex s) 8#64 s.flags
        rip := s.rip + 4#64} := by
      simp [mid, add, step, live, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg,
        Cpu.setFlags, Cpu.setRip, Value.writeView_q, Flags.addResult, q_trunc, copyIndex, wellFormed2, Operand.isMem]
    have midLive : mid.ms = none := by rw [move]; exact ms
    have compare : ready = {mid with
        flags := Flags.sub .q (copyIndex mid) 64#64 mid.flags
        rip := mid.rip + 4#64} := by
      change step ⟨.bin .cmp .q (.reg .rcx) (.imm 64#64), 4⟩ mid = _
      rw [step_cmp_reg_imm _ _ _ midLive]
      simp [Cpu.getReg, q_trunc, copyIndex]
    change CopyControl .word s (step ⟨.jcc .b (-23#64), 2⟩ ready)
    refine control_summary .word s ready _ (by rw [compare]; exact midLive) ?_ ?_ ?_ ?_ ?_ branchAddress
    · rw [compare, move]; simp [CopyWidth.after, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    · rw [compare, move]; rfl
    · rw [compare, below]; rfl
    · rw [compare, move]
    · rw [compare, move]; simp [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  · let inc : Instr := ⟨.un .inc .q (.reg .rcx), 3⟩
    let mid := step inc s
    let test : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r15), 3⟩
    let ready := step test mid
    have move : mid = {s with
        regs := s.regs.set .rcx (copyIndex s + 1#64)
        flags := Flags.inc .q (copyIndex s) s.flags
        rip := s.rip + 3#64} := by
      change step ⟨.un .inc .q (.reg .rcx), 3⟩ s = _
      rw [step_inc_reg _ _ ms]
      simp [Cpu.getReg, Value.writeView_q, Flags.addResult, q_trunc, copyIndex]
    have midLive : mid.ms = none := by rw [move]; exact ms
    have len : mid.regs.get .r15 = s.regs.get .r15 := by
      rw [move]
      exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r15)
    have compare : ready = {mid with
        flags := Flags.sub .q (copyIndex mid) (s.regs.get .r15) mid.flags
        rip := mid.rip + 3#64} := by
      change step ⟨.bin .cmp .q (.reg .rcx) (.reg .r15), 3⟩ mid = _
      rw [step_cmp_reg_reg _ _ _ midLive]
      simp [Cpu.getReg, q_trunc, copyIndex, len]
    change CopyControl .byte s (step ⟨.jcc .b (-21#64), 2⟩ ready)
    refine control_summary .byte s ready _ (by rw [compare]; exact midLive) ?_ ?_ ?_ ?_ ?_ branchAddress
    · rw [compare, move]; simp [CopyWidth.after, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    · rw [compare, move]; rfl
    · rw [compare, below]; rfl
    · rw [compare, move]
    · rw [compare, move]; simp [BitVec.add_assoc, BitVec.sub_eq_add_neg]

end Crypto.ChaCha20.X86_64
