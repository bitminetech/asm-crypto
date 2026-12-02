import Proofs.AES128CTR.X86EncryptControl
import Proofs.HMACSHA256.X86Setup

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (direct_call)

theorem aes_direct_call_effect (s : Cpu) (disp : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + disp) = true) :
    let out := step ⟨.call (.rel disp), 5⟩ s
    out.rip = s.rip + 5#64 + disp ∧ out.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    out.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) ∧ out.ms = none ∧
    (∀ r, r ≠ .rsp → out.regs.get r = s.regs.get r) := by
  dsimp only
  rw [direct_call s disp live target]
  refine ⟨rfl, ?_, rfl, live, ?_⟩
  · simp only [Cpu.setRip, Cpu.push, Size.bytes, Cpu.setReg, Cpu.writeMem, Value.writeView_q, Regs.get_set_same]
    rfl
  · intro r keep
    simp only [Cpu.setRip, Cpu.push, Size.bytes, Cpu.setReg, Cpu.writeMem, Value.writeView_q]
    exact Regs.get_set_ne _ _ _ _ keep.symm

theorem first_round_index (s : Cpu) (live : s.ms = none) :
    let out := step startRound s
    out.regs = s.regs.set .r12 1#64 ∧ out.ms = none ∧ out.mem = s.mem ∧ out.rip = s.rip + 6#64 := by
  dsimp only
  rw [startRound, step_mov_reg_imm _ _ _ live]
  simp [Size.mask, Value.writeView, Value.trunc, live]

private theorem increment_round_size (n : Fin 10) :
    let current := BitVec.ofNat 64 (n.val + 1)
    let next := BitVec.ofNat 64 (n.val + 2)
    Flags.addResult .q current 1#64 = next := by
  fin_cases n <;> decide +kernel

private theorem continue_round (n : Fin 10) (f : Flags) :
    Cc.be.eval (Flags.sub .q (BitVec.ofNat 64 (n.val + 2)) 10#64 f) = decide (n.val + 1 < 10) := by
  fin_cases n <;> simp [Cc.eval, Flags.sub, Flags.subResult, Flags.subCF, Flags.fromResult, Value.isZero,
    Value.trunc, Value.uval, Size.mask]

theorem encrypt_round_latch_effect (base : Val) (s : Cpu) (n : Fin 10) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 (n.val + 1))
    (pc : s.rip = encryptPC base 0x59) (loop : canonical (encryptPC base 0x36) = true) :
    let out := execute encryptRoundLatch s
    out.regs = s.regs.set .r12 (BitVec.ofNat 64 (n.val + 2)) ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = encryptPC base (if n.val + 1 < 10 then 0x36 else 0x62) := by
  let count := BitVec.ofNat 64 (n.val + 1)
  let next := BitVec.ofNat 64 (n.val + 2)
  let ready : Cpu := { s with
    regs := s.regs.set .r12 next
    flags := Flags.sub .q next 10#64 (Flags.inc .q count s.flags)
    rip := s.rip + 7#64 }
  have cmp : execute (encryptRoundLatch.take 2) s = ready := by
    change step ⟨.bin .cmp .q (.reg .r12) (.imm 10#64), 4⟩ (step ⟨.un .inc .q (.reg .r12), 3⟩ s) = _
    rw [step_inc_reg _ _ live, step_cmp_reg_imm _ _ _ (by exact live)]
    simp [Cpu.getReg, Value.writeView_q, Value.trunc_q, index, increment_round_size, ready, count, next, BitVec.add_assoc]
  have jump : ready.rip + 2#64 + (-44#64) = encryptPC base 0x36 := by
    change s.rip + 7#64 + 2#64 + (-44#64) = _
    rw [pc, encryptPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have finish : ready.rip + 2#64 = encryptPC base 0x62 := by
    change s.rip + 7#64 + 2#64 = _
    rw [pc, encryptPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  dsimp only
  have shape : execute encryptRoundLatch s = step ⟨.jcc .be (-44#64), 2⟩ (execute (encryptRoundLatch.take 2) s) := rfl
  rw [shape, cmp, step_jcc _ _ (show ready.ms = none from live) (fun _ => by rw [jump]; exact loop)]
  rw [show Cc.be.eval ready.flags = decide (n.val + 1 < 10) from continue_round n _]
  by_cases more : n.val + 1 < 10
  · simp only [more, decide_true, if_true]
    exact ⟨rfl, rfl, live, jump⟩
  · simp [more, finish, ready, next, live]

end Crypto.AES128CTR.X86_64
