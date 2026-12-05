import Proofs.BlsFpFromBytes.X86Choice

namespace Crypto.BlsFpFromBytes.X86_64

set_option maxRecDepth 26000
set_option maxHeartbeats 5000000

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move)
open Crypto.BlsFpCanonical.X86_64 (locals nestedEntry)
open Crypto.HMACSHA256.X86_64 (pushedMemory move_reg lea_stack)

def setupState (s : Cpu) : Cpu :=
  {s with regs := ((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rsp)).set .rdx (s.rip + BitVec.ofNat 64 (x86PoolDelta + 104 - 160))
          rip := s.rip + 14#64}

private def loadRadix : Instr :=
  ⟨.lea .q .rdx {ripRel := true, disp := BitVec.ofNat 64 (x86PoolDelta + 104 - x86CallOffset)}, 7⟩

private theorem locate_radix (s : Cpu) (live : s.ms = none) :
    step loadRadix s = {s with
      regs := s.regs.set .rdx (s.rip + BitVec.ofNat 64 (7 + (x86PoolDelta + 104 - x86CallOffset)))
      rip := s.rip + 7#64} := by
  simp [loadRadix, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]
  rfl

set_option maxHeartbeats 3000000 in
theorem setup_effect (s : Cpu) (live : s.ms = none) : execute validSetup s = setupState s := by
  have mov := move_reg s .rdi .rbx 3 live
  let u := {s with regs := s.regs.set .rdi (s.regs.get .rbx), rip := s.rip + 3#64}
  have lea := lea_stack u .rsi 0 4 live
  let v := {u with regs := u.regs.set .rsi (u.regs.get .rsp + 0#64), rip := u.rip + 4#64}
  have radix := locate_radix v live
  change step loadRadix (step ⟨.lea .q .rsi {base := some .rsp}, 4⟩
    (step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s)) = _
  rw [mov]
  change step loadRadix (step ⟨.lea .q .rsi {base := some .rsp}, 4⟩ u) = _
  rw [lea]
  change step loadRadix v = _
  rw [radix]
  simp only [u, v, setupState, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp),
    BitVec.add_zero, BitVec.add_assoc, x86PoolDelta, x86CallOffset]
  rfl

def prepared (s : Cpu) : Cpu := setupState (decided s)
def called (s : Cpu) : Cpu := step call (prepared s)

theorem prepared_effect {base : Val} (c : Invocation base) :
    execute validSetup (decided c.cpu) = prepared c.cpu := setup_effect _ (decision_live c)

theorem prepared_stack {base : Val} (c : Invocation base) :
    (prepared c.cpu).regs.get .rsp = locals c.cpu := by
  unfold prepared setupState
  simp only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp), Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp)]
  exact (decision_reg c .rsp (by decide)).trans (loaded_stack c.cpu)

private theorem update_status (s : Cpu) (regs : Regs) (pc : Val) :
    ({s with regs := regs, rip := pc} : Cpu).ms = s.ms := rfl

private theorem setup_status (s : Cpu) : (setupState s).ms = s.ms := by
  unfold setupState
  exact update_status _ _ _

private theorem prepared_status (s : Cpu) : (prepared s).ms = (decided s).ms := by
  unfold prepared
  exact setup_status (decided s)

theorem prepared_live {base : Val} (c : Invocation base) : (prepared c.cpu).ms = none :=
  (prepared_status c.cpu).trans (decision_live c)

theorem prepared_pc {base : Val} (c : Invocation base) (valid : c.valid) :
    (prepared c.cpu).rip = base + 174#64 := by
  change (decided c.cpu).rip + 14#64 = _
  rw [decision_pc, if_pos valid, BitVec.add_assoc]; rfl

private theorem pc_stack_update_live (s : Cpu) (stack pc : Val) (m : Mem) :
    ({s with regs := s.regs.set .rsp stack, rip := pc, mem := m} : Cpu).ms = s.ms := rfl

theorem call_effect {base : Val} (s : Cpu) (site : s.rip = base + 174#64) (live : s.ms = none)
    (target : canonical (multiplyBase base) = true) :
    step call s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (continueAt base)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := multiplyBase base} := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (x86MulDelta - (x86CallOffset + 5)) = multiplyBase base := by
    rw [site, multiplyBase, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have next : s.rip + 5#64 = continueAt base := by rw [site, continueAt, BitVec.add_assoc]; rfl
  unfold call
  rw [step_call_rel _ live (by rw [address]; exact target), address, next]
  rfl

structure CallReady {base : Val} (c : Invocation base) : Prop where
  stack : (called c.cpu).regs.get .rsp = nestedEntry c.cpu
  left : (called c.cpu).regs.get .rsi = locals c.cpu
  right : (called c.cpu).regs.get .rdx = (radixRegion base).base
  destination : (called c.cpu).regs.get .rdi = (outputRegion c.cpu).base
  memory : (called c.cpu).mem = ((loaded c.cpu).mem).writeSize .q (nestedEntry c.cpu) (continueAt base)
  pc : (called c.cpu).rip = multiplyBase base
  live : (called c.cpu).ms = none

attribute [local irreducible] decided loaded

theorem call_ready {base : Val} (c : Invocation base) (valid : c.valid) : CallReady c := by
  have stack : (decided c.cpu).regs.get .rsp = locals c.cpu :=
    (decision_reg c .rsp (by decide)).trans (loaded_stack c.cpu)
  have output : (decided c.cpu).regs.get .rbx = (outputRegion c.cpu).base :=
    (decision_reg c .rbx (by decide)).trans (loaded_output c.cpu)
  have neg : locals c.cpu - 8#64 = nestedEntry c.cpu := by
    rw [locals, nestedEntry, BitVec.sub_sub]; rfl
  have live := prepared_live c
  have radix : (decided c.cpu).rip + BitVec.ofNat 64 (x86PoolDelta + 104 - 160) = (radixRegion base).base := by
    rw [decision_pc c, if_pos valid, radixRegion, BitVec.add_assoc]; rfl
  have jump : called c.cpu = {(prepared c.cpu) with
      mem := (prepared c.cpu).mem.writeSize .q ((prepared c.cpu).regs.get .rsp - 8#64) (continueAt base)
      regs := (prepared c.cpu).regs.set .rsp ((prepared c.cpu).regs.get .rsp - 8#64)
      rip := multiplyBase base} := call_effect _ (prepared_pc c valid) live c.target
  constructor <;> rw [jump]
  · simp [prepared, setupState, Regs.get_set_ne, Regs.get_set_same, stack, neg]
  · simp [prepared, setupState, Regs.get_set_ne, Regs.get_set_same, stack]
  · simpa [prepared, setupState, Regs.get_set_ne, Regs.get_set_same] using radix
  · simpa [prepared, setupState, Regs.get_set_ne, Regs.get_set_same] using output
  · simp [prepared, setupState, Regs.get_set_ne, stack, neg, decision_memory c]
  · rw [pc_stack_update_live]
    exact live

end Crypto.BlsFpFromBytes.X86_64
