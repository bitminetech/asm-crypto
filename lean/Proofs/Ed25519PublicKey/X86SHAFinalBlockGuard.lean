import Proofs.Ed25519PublicKey.X86SHAFinalPaddingData

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.ChaCha20.X86_64 (below)

structure SHAFinalBlockGuardView (s out : Cpu) : Prop where
  registers : out.regs = s.regs.set .rcx 32#64
  memory : out.mem = s.mem
  pc : out.rip = s.rip + 50#64
  live : out.ms = none

private def readCount : Instr := ⟨.mov .q (.reg .rcx) (atBase .rbx 64), 4⟩
private def maskCount : Instr := ⟨.bin .and .q (.reg .rcx) (.imm 127#64), 4⟩
private def compareCount : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 112#64), 4⟩
private def takeLength : Instr := ⟨.jcc .b 36#64, 2⟩

set_option maxRecDepth 8192 in
theorem shaFinalBlockGuard_effect (s : Cpu) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = 32#64)
    (target : canonical (s.rip + 50#64) = true) :
    SHAFinalBlockGuardView s (run finalOnlyOneBlock s) := by
  let loaded := step readCount s
  let masked := step maskCount loaded
  let tested := step compareCount masked
  have load : loaded = {s with regs := s.regs.set .rcx 32#64, rip := s.rip + 4#64} := by
    unfold loaded readCount
    rw [Crypto.Poly1305.X86_64.step_mov _ _ _ _ live (by decide) (by decide)]
    simp [atBase, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, Ea.addr, Ea.offset, count]
  have maskReg : masked.regs = s.regs.set .rcx 32#64 := by
    rw [show masked = step maskCount loaded from rfl, load]
    simp (config := {decide := true}) [maskCount, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Value.writeView_q, Value.trunc_q, Regs.get_set_same, Regs.set_set_same]
  have maskView : masked.mem = s.mem ∧ masked.rip = s.rip + 8#64 ∧ masked.ms = none := by
    rw [show masked = step maskCount loaded from rfl, load]
    simp (config := {decide := true}) [maskCount, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, BitVec.add_assoc]
  have maskValue : masked.regs.get .rcx = 32#64 := by rw [maskReg, Regs.get_set_same]
  have test : tested = {masked with
      flags := Flags.sub .q 32#64 112#64 masked.flags
      rip := masked.rip + 4#64} := by
    simp [tested, compareCount, step, Cpu.stopped, maskView.2.2, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, maskValue]
  have taken : Cc.b.eval tested.flags = true := by rw [test, below]; decide
  have branchSite : tested.rip + 2#64 + 36#64 = s.rip + 50#64 := by
    rw [test, maskView.2.1]
    simp only [BitVec.add_assoc]
    rfl
  have shape : run finalOnlyOneBlock s = step takeLength tested := rfl
  rw [shape]
  unfold takeLength
  rw [step_jcc _ _ (show tested.ms = none by rw [test]; exact maskView.2.2)
    (fun _ => by rwa [branchSite]), taken, branchSite, test]
  exact ⟨maskReg, maskView.1, rfl, maskView.2.2⟩

end Crypto.Ed25519.PublicKey.X86_64
