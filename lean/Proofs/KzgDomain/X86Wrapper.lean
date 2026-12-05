import Proofs.KzgDomain.X86Code

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_pc framed_stack frame_effect)
open Crypto.Poly1305.X86_64 (execute_append move)

def rootsReady (s : Cpu) : Cpu :=
  let entered := framed s
  {entered with
    regs := (entered.regs.set .rbx (s.regs.get .rdi)).set .rsi 4096#64
    rip := s.rip + 22#64}

def reversalReady (s : Cpu) : Cpu :=
  {s with
    regs := ((s.regs.set .rdi (s.regs.get .rbx)).set .rsi 4096#64).set .rdx 32#64
    rip := s.rip + 13#64}

set_option maxHeartbeats 3000000 in
theorem prepare_roots_effect (s : Cpu) (live : s.ms = none) :
    execute prepareRoots s = rootsReady s := by
  rw [prepareRoots, execute_append, frame_effect s live]
  have active : (framed s).ms = none := live
  have original : (framed s).regs.get .rdi = s.regs.get .rdi := by
    simp [framed, Crypto.HMACSHA256.X86_64.saveSlots, Crypto.HMACSHA256.X86_64.saveRegister,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ GPR.rsp)]
  let current := framed s
  have moved : step (move .rbx .rdi) current =
      {current with regs := current.regs.set .rbx (s.regs.get .rdi), rip := current.rip + 3#64} := by
    unfold move
    rw [step_mov_reg_reg _ _ _ active]
    simp [Cpu.setReg, Cpu.setRip, Cpu.getReg, current, original, Value.writeView_q, Value.trunc_q]
  let next := (step (move .rbx .rdi) current)
  have running : next.ms = none := by rw [show next = _ from moved]; exact active
  change step sizeArg next = _
  unfold sizeArg
  rw [step_mov_reg_imm _ _ _ running, show next = _ from moved]
  simp [Cpu.setReg, Cpu.setRip, Cpu.getReg, Value.writeView, Value.trunc, rootsReady, current, framed_pc, BitVec.add_assoc]
  rfl

theorem prepare_reversal_effect (s : Cpu) (live : s.ms = none) :
    execute prepareReversal s = reversalReady s := by
  unfold prepareReversal
  change step itemArg (step sizeArg (step (move .rdi .rbx) s)) = _
  have moved : step (move .rdi .rbx) s = {s with regs := s.regs.set .rdi (s.regs.get .rbx), rip := s.rip + 3#64} := by
    unfold move
    rw [step_mov_reg_reg _ _ _ live]
    simp [Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q]
  rw [moved]
  unfold sizeArg itemArg
  rw [step_mov_reg_imm .d .rsi 4096#64 (by exact live)]
  rw [step_mov_reg_imm .d .rdx 32#64 (by exact live)]
  simp [Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, reversalReady, BitVec.add_assoc]
  rfl

theorem roots_call_effect (base : Val) (s : Cpu) (pc : s.rip = base + 22#64) (live : s.ms = none)
    (target : canonical (rootsBase base) = true) :
    step rootsCall s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 27#64)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := rootsBase base} := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (x86RootsDelta - x86RootsCall - 5) = rootsBase base := by
    rw [pc, rootsBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have link : s.rip + 5#64 = base + 27#64 := by rw [pc, BitVec.add_assoc]; rfl
  unfold rootsCall Crypto.Kzg.RootsOfUnity.X86_64.nearCall
  rw [step_call_rel _ live (by rw [address]; exact target), address, link]
  rfl

theorem reversal_call_effect (base : Val) (s : Cpu) (pc : s.rip = base + 40#64) (live : s.ms = none)
    (target : canonical (reversalBase base) = true) :
    step reversalCall s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 45#64)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := reversalBase base} := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (x86ReversalDelta - x86ReversalCall - 5) = reversalBase base := by
    rw [pc, reversalBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have link : s.rip + 5#64 = base + 45#64 := by rw [pc, BitVec.add_assoc]; rfl
  unfold reversalCall Crypto.Kzg.RootsOfUnity.X86_64.nearCall
  rw [step_call_rel _ live (by rw [address]; exact target), address, link]
  rfl

end Crypto.Kzg.Domain.X86_64
