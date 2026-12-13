import Proofs.KzgShiftVals.X86Code
import Proofs.KzgBitReversal.X86Control
import Proofs.Poly1305.X86Emit

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86
open Crypto.KzgBitReversal.X86_64 (compare_effect)
open Crypto.ChaCha20.X86_64 (execute below)

def tested (s : Cpu) := execute testIndex s

theorem test_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 107#64) = true) :
    let out := tested s
    out.rip = (if (s.regs.get .r13).toNat < (s.regs.get .rbp).toNat then s.rip + 5#64 else s.rip + 107#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  let mid := step (Crypto.KzgBitReversal.X86_64.compare .r13 .rbp) s
  have compared := compare_effect s .r13 .rbp live
  have running : mid.ms = none := by rw [show mid = _ from compared]; exact live
  have fallthrough : mid.rip + 2#64 = s.rip + 5#64 := by
    rw [show mid = _ from compared, BitVec.add_assoc]
    rfl
  have taken : mid.rip + 2#64 + 102 = s.rip + 107#64 := by rw [fallthrough, BitVec.add_assoc]; rfl
  have flags : Cc.ae.eval mid.flags = !(decide ((s.regs.get .r13).toNat < (s.regs.get .rbp).toNat)) := by
    rw [show mid = _ from compared]
    change Bool.not (Cc.b.eval (Flags.sub .q (s.regs.get .r13) (s.regs.get .rbp) s.flags)) = _
    rw [below]
  have serial : tested s = step ⟨.jcc .ae 102, 2⟩ mid := rfl
  rw [serial]
  dsimp only
  rw [step_jcc _ _ running (fun _ => by rwa [taken]), flags, taken, fallthrough]
  by_cases more : (s.regs.get .r13).toNat < (s.regs.get .rbp).toNat <;>
    simp [more, Cpu.setRip, show mid = _ from compared, live]

theorem test_pc {base : Val} {s : Cpu} {i n : Nat} (pc : s.rip = base + 0x43#64)
    (live : s.ms = none) (index : s.regs.get .r13 = BitVec.ofNat 64 i)
    (size : s.regs.get .rbp = BitVec.ofNat 64 n) (order : i ≤ n) (fits : n < 2 ^ 64)
    (target : canonical (base + 0xae#64) = true) :
    (tested s).rip = base + (if i < n then 0x48#64 else 0xae#64) := by
  have place : s.rip + 107#64 = base + 0xae#64 := by rw [pc, BitVec.add_assoc]; rfl
  have effect := (test_effect s live (place.symm ▸ target)).1
  change (tested s).rip = _ at effect
  rw [effect, index, size, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (order.trans_lt fits), Nat.mod_eq_of_lt fits]
  by_cases more : i < n
  · rw [if_pos more, if_pos more, pc, BitVec.add_assoc]
    rfl
  · rw [if_neg more, if_neg more, place]

def advanced (s : Cpu) := execute nextIndex s

theorem advance_effect {base : Val} {s : Cpu} (pc : s.rip = base + 0xa8#64)
    (live : s.ms = none) (target : canonical (base + 0x43#64) = true) :
    (advanced s).rip = base + 0x43#64 ∧
      (advanced s).regs = s.regs.set .r13 (s.regs.get .r13 + 1#64) ∧
      (advanced s).mem = s.mem ∧ (advanced s).ms = none := by
  let add : Instr := ⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩
  let jump : Instr := ⟨.jmp (.rel (-107#64)), 2⟩
  let mid := step add s
  have moved : mid = {s with
    regs := s.regs.set .r13 (s.regs.get .r13 + 1#64),
    flags := Flags.add .q (s.regs.get .r13) 1#64 s.flags,
    rip := s.rip + 4#64} := by
    dsimp only [mid, add]
    rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl]
    simp [Cpu.readOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView_q, Crypto.Poly1305.addWord_add]
  have running : mid.ms = none := by rw [moved]; exact live
  have destination : mid.rip + 2#64 + (-107#64) = base + 0x43#64 := by
    rw [moved, pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have shape : advanced s = step jump mid := rfl
  rw [shape, show jump = ⟨.jmp (.rel (-107#64)), 2⟩ from rfl, step_jmp_rel _ running (destination.symm ▸ target), destination]
  simp [Cpu.setRip, moved, live]

end Crypto.Kzg.ShiftVals.X86_64
