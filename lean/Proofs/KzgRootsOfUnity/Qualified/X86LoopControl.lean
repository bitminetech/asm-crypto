import Proofs.KzgRootsOfUnity.Qualified.X86Fragments
import Proofs.KzgBitReversal.X86Control
import Proofs.Poly1305.X86Emit

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86
open Crypto.KzgBitReversal.X86_64 (compare_effect)
open Crypto.ChaCha20.X86_64 (execute below)

theorem guard_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 35#64) = true) :
    let out := execute testIndex s
    out.rip = (if (s.regs.get .r12).toNat < (s.regs.get .rbp).toNat then s.rip + 5#64 else s.rip + 35#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  let mid := step (Crypto.KzgBitReversal.X86_64.compare .r12 .rbp) s
  have compared := compare_effect s .r12 .rbp live
  have running : mid.ms = none := by rw [show mid = _ from compared]; exact live
  have fallthrough : mid.rip + 2#64 = s.rip + 5#64 := by
    rw [show mid = _ from compared, BitVec.add_assoc]
    rfl
  have taken : mid.rip + 2#64 + 30 = s.rip + 35#64 := by rw [fallthrough, BitVec.add_assoc]; rfl
  have flags : Cc.ae.eval mid.flags = !(decide ((s.regs.get .r12).toNat < (s.regs.get .rbp).toNat)) := by
    rw [show mid = _ from compared]
    change Bool.not (Cc.b.eval (Flags.sub .q (s.regs.get .r12) (s.regs.get .rbp) s.flags)) = _
    rw [below]
  have serial : execute testIndex s = step ⟨.jcc .ae 30, 2⟩ mid := rfl
  rw [serial]
  dsimp only
  rw [step_jcc _ _ running (fun _ => by rwa [taken]), flags, taken, fallthrough]
  by_cases swaps : (s.regs.get .r12).toNat < (s.regs.get .rbp).toNat <;>
    simp [swaps, Cpu.setRip, show mid = _ from compared, live]

def afterGuard (s : Cpu) := execute testIndex s

theorem guard_pc {base : Val} {s : Cpu} {i order : Nat} (pc : s.rip = base + 0xa4#64)
    (live : s.ms = none) (index : s.regs.get .r12 = BitVec.ofNat 64 i)
    (limit : s.regs.get .rbp = BitVec.ofNat 64 order)
    (indexFits : i ≤ order) (orderFits : order ≤ 2 ^ 32)
    (target : canonical (base + 0xc7#64) = true) :
    (afterGuard s).rip = base + (if i < order then 0xa9#64 else 0xc7#64) := by
  have place : s.rip + 35#64 = base + 0xc7#64 := by rw [pc, BitVec.add_assoc]; rfl
  have effect := (guard_effect s live (place.symm ▸ target)).1
  change (afterGuard s).rip = _ at effect
  rw [effect, index, limit, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : order < 2 ^ 64)]
  by_cases again : i < order
  · rw [if_pos again, if_pos again, pc, BitVec.add_assoc]
    rfl
  · rw [if_neg again, if_neg again, place]

def afterLatch (s : Cpu) := execute advanceIndex s

theorem latch_effect {base : Val} {s : Cpu} (pc : s.rip = base + 0xc1#64)
    (live : s.ms = none) (target : canonical (base + 0xa4#64) = true) :
    (afterLatch s).rip = base + 0xa4#64 ∧
      (afterLatch s).regs = s.regs.set .r12 (s.regs.get .r12 + 1#64) ∧
      (afterLatch s).mem = s.mem ∧ (afterLatch s).ms = none := by
  let a : Instr := ⟨.bin .add .q (.reg .r12) (.imm 1), 4⟩
  let j : Instr := ⟨.jmp (.rel (-35#64)), 2⟩
  let t := step a s
  have eff : t = {s with
    regs := s.regs.set .r12 (s.regs.get .r12 + 1#64),
    flags := Flags.add .q (s.regs.get .r12) 1#64 s.flags,
    rip := s.rip + 4#64} := by
    dsimp only [t, a]
    rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl]
    simp [Cpu.readOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView_q, Crypto.Poly1305.addWord_add]
  have tlive : t.ms = none := by rw [eff]; exact live
  have jump : t.rip + 2#64 + (-35#64) = base + 0xa4#64 := by
    rw [eff, pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have out : afterLatch s = step j t := rfl
  rw [out, show j = ⟨.jmp (.rel (-35#64)), 2⟩ from rfl, step_jmp_rel _ tlive (jump.symm ▸ target), jump]
  simp [Cpu.setRip, eff, live]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
