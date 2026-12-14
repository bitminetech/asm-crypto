import Proofs.AES128CTR.X86MixTransferLoop
import Proofs.AES128CTR.X86BitsliceLeaf

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def mixReserve : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 72#64), 4⟩
def mixRelease : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 72#64), 4⟩
def mixResetIndex : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
def mixEnterCode : List Instr := [mixReserve, mixResetIndex]
def mixStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def mixLeaveCode : List Instr := [mixStatus, mixRelease, ⟨.ret, 1⟩]
def mixStack (s : Cpu) : Val := s.regs.get .rsp - 72#64

theorem mix_frame_bound :
    ((mixInstructions.drop 1).take 2).mapM decodeChunk = some mixEnterCode ∧
    (mixInstructions.drop 1)[73]?.bind decodeChunk = some mixResetIndex ∧
    (mixInstructions.drop 1)[79]?.bind decodeChunk = some mixResetIndex ∧
    ((mixInstructions.drop 1).drop 85).mapM decodeChunk = some mixLeaveCode := by
  decide +kernel

private theorem mix_reserve_effect (s : Cpu) (live : s.ms = none) :
    step mixReserve s = {s with
      regs := s.regs.set .rsp (mixStack s)
      flags := Flags.sub .q (s.regs.get .rsp) 72#64 s.flags
      rip := s.rip + 4#64} := by
  rw [mixReserve, step_sub_reg_imm _ _ _ live, Value.writeView_q]
  simp [Cpu.getReg, Flags.subResult, mixStack]

theorem mix_release_effect (s : Cpu) (live : s.ms = none) :
    step mixRelease s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 72#64)
      flags := Flags.add .q (s.regs.get .rsp) 72#64 s.flags
      rip := s.rip + 4#64} := by
  rw [mixRelease, step_add_reg_op .q .rsp false (.imm 72#64) live rfl]
  simp [Cpu.getReg, Cpu.readOperand, Flags.addResult, Value.writeView_q]

theorem mix_reset_effect (s : Cpu) (live : s.ms = none) :
    let out := step mixResetIndex s
    out.regs = s.regs.set .rcx 0#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 2#64 := by
  dsimp only
  rw [mixResetIndex, step_xor_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.writeView, Value.trunc, Size.mask, live]

theorem mix_enter_effect (s : Cpu) (live : s.ms = none) :
    let out := execute mixEnterCode s
    out.regs = (s.regs.set .rsp (mixStack s)).set .rcx 0#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + 6#64 := by
  let before := step mixReserve s
  have reserved := mix_reserve_effect s live
  have active : before.ms = none := by dsimp only [before]; rwa [reserved]
  obtain ⟨regs, mem, running, pc⟩ := mix_reset_effect before active
  have shape : execute mixEnterCode s = step mixResetIndex before := rfl
  dsimp only
  rw [shape, regs, mem, running, pc]
  simp [before, reserved, BitVec.add_assoc]

theorem mix_status_effect (s : Cpu) (live : s.ms = none) :
    let out := step mixStatus s
    out.regs = s.regs.set .rax 0#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 2#64 := by
  dsimp only
  rw [mixStatus, step_xor_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.writeView, Value.trunc, Size.mask, live]

private theorem mix_release_return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 72#64)) = true) :
    let out := execute [mixRelease, ⟨.ret, 1⟩] s
    out.regs.get .rsp = s.regs.get .rsp + 80#64 ∧
    (∀ r, r ≠ .rsp → out.regs.get r = s.regs.get r) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp + 72#64) ∧ out.mem = s.mem ∧ out.ms = none := by
  let before := step mixRelease s
  have released : before = _ := mix_release_effect s live
  have wake : before.ms = none := by rw [released]; exact live
  have stack : before.regs.get .rsp = s.regs.get .rsp + 72#64 := by
    rw [released]
    change (s.regs.set .rsp _).get .rsp = _
    exact Regs.get_set_same _ _ _
  have mem : before.mem = s.mem := by rw [released]
  have link : canonical (before.mem.readSize .q (before.regs.get .rsp)) = true := by rwa [stack, mem]
  obtain ⟨sp, regs, pc, contents, running⟩ := leaf_ret_values before wake link
  have shape : execute [mixRelease, ⟨.ret, 1⟩] s = step ⟨.ret, 1⟩ before := rfl
  dsimp only
  rw [shape]
  refine ⟨?_, ?_, ?_, contents.trans mem, running⟩
  · rw [sp, stack, BitVec.add_assoc]
    rfl
  · intro r keep
    rw [regs r keep, released]
    change (s.regs.set .rsp _).get r = _
    exact Regs.get_set_ne _ _ _ _ keep.symm
  · rw [pc, mem, stack]

theorem mix_leave_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 72#64)) = true) :
    let out := execute mixLeaveCode s
    out.regs.get .rsp = s.regs.get .rsp + 80#64 ∧
    (∀ r, r ≠ .rsp → r ≠ .rax → out.regs.get r = s.regs.get r) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp + 72#64) ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.regs.get .rax = 0#64 := by
  let z := step mixStatus s
  obtain ⟨regs, memory, active, _⟩ := mix_status_effect s live
  have kept (r : GPR) (h : r ≠ .rax) : z.regs.get r = s.regs.get r := by
    change (step mixStatus s).regs.get r = _
    rw [regs]
    exact Regs.get_set_ne _ _ _ _ h.symm
  have stack := kept .rsp (by decide)
  have target' : canonical (z.mem.readSize .q (z.regs.get .rsp + 72#64)) = true := by
    rw [stack, show z.mem = _ from memory]
    exact target
  obtain ⟨sp, saved, ret, mem, status⟩ := mix_release_return_effect z active target'
  refine ⟨sp.trans (congrArg (· + 80#64) stack), fun r rsp rax => (saved r rsp).trans (kept r rax),
    ?_, mem.trans memory, status, ?_⟩
  · change (execute [mixRelease, ⟨.ret, 1⟩] z).rip = _
    rw [ret, stack, show z.mem = _ from memory]
  · rw [show (execute mixLeaveCode s).regs.get .rax = _ from saved .rax (by decide), regs]
    exact Regs.get_set_same _ _ _

end Crypto.AES128CTR.X86_64
