import Proofs.BlsFp12CyclotomicPow.X86Code
import Proofs.HKDFSHA256.X86ExpandSeedCode

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

theorem dispatch_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 0x224#64) = true) :
    let out := execute dispatch s
    out.rip = s.rip + (if s.regs.get .r12 = 0#64 then 9#64 else 0x224#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [dispatch, execute, Crypto.KzgBitReversal.X86_64.test, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg .q .r12 .r12 live]
  rw [step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 3#64 + 6#64 + 0x21b#64) = true
    simpa only [BitVec.add_assoc] using target)]
  by_cases zero : s.regs.get .r12 = 0#64 <;>
    simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg, Value.trunc_q,
      live, zero, BitVec.add_assoc]

theorem decrement_effect (s : Cpu) (live : s.ms = none) :
    step decrement s =
      {s with regs := s.regs.set .r13 (s.regs.get .r13 - 1#64),
              flags := Flags.sub .q (s.regs.get .r13) 1#64 s.flags, rip := s.rip + 4#64} := by
  simp [decrement, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Flags.subResult, Value.trunc_q]

private theorem counter_sign :
    ∀ i : Fin 64, Value.msb .q (BitVec.ofNat 64 i.val - 1#64) = decide (i.val = 0) := by
  decide +kernel

theorem decrement_sign (s : Cpu) (i : Fin 64) (live : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val) :
    (step decrement s).flags.sf = decide (i.val = 0) := by
  rw [decrement_effect s live]
  change (Flags.sub .q (s.regs.get .r13) 1#64 s.flags).sf = _
  rw [counter]
  simpa [Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q] using counter_sign i

theorem initial_latch (s : Cpu) (i : Fin 64) (live : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip + 51#64) = true) :
    let out := step ⟨.jcc .s 45#64, 2⟩ (step decrement s)
    out.rip = s.rip + (if i.val = 0 then 51#64 else 6#64) ∧
      out.regs = s.regs.set .r13 (BitVec.ofNat 64 i.val - 1#64) ∧ out.mem = s.mem ∧ out.ms = none := by
  have sign := decrement_sign s i live counter
  have shape := decrement_effect s live
  have launch : (step decrement s).ms = none := by rw [shape]; exact live
  rw [step_jcc _ _ launch (fun _ => by
    rw [shape]
    change canonical (s.rip + 4#64 + 2#64 + 45#64) = true
    simpa only [BitVec.add_assoc] using target)]
  change (if (step decrement s).flags.sf then _ else _) = _ ∧ _ ∧ _ ∧ _
  rw [sign, shape]
  by_cases zero : i.val = 0 <;> simp [zero, counter, BitVec.add_assoc, live]

theorem round_latch (s : Cpu) (i : Fin 64) (live : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip - 39#64) = true) :
    let out := step ⟨.jcc .ns (-45#64), 2⟩ (step decrement s)
    out.rip = (if i.val = 0 then s.rip + 6#64 else s.rip - 39#64) ∧
      out.regs = s.regs.set .r13 (BitVec.ofNat 64 i.val - 1#64) ∧ out.mem = s.mem ∧ out.ms = none := by
  have sign := decrement_sign s i live counter
  have shape := decrement_effect s live
  have launch : (step decrement s).ms = none := by rw [shape]; exact live
  have jumped : s.rip + 4#64 + 2#64 + (-45#64) = s.rip - 39#64 := by bv_omega
  rw [step_jcc _ _ launch (fun _ => by
    rw [shape]
    change canonical (s.rip + 4#64 + 2#64 + (-45#64)) = true
    rwa [jumped])]
  change (if !(step decrement s).flags.sf then _ else _) = _ ∧ _ ∧ _ ∧ _
  rw [sign, shape]
  by_cases zero : i.val = 0 <;> simp [zero, counter, BitVec.add_assoc, live] <;> bv_omega

end Crypto.BlsFp12CyclotomicPow.X86_64
