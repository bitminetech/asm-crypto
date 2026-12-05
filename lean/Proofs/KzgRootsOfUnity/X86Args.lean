import Proofs.KzgRootsOfUnity.X86Invocation
import Proofs.KzgFrInverse.X86SetupEffects

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

private theorem stack_address_effect (s : Cpu) (r : GPR) (offset : Val) (width : Nat)
    (live : s.ms = none) :
    step (stackAddress r offset width) s =
      { s with
        regs := s.regs.set r (s.regs.get .rsp + offset),
        rip := s.rip + BitVec.ofNat 64 width} := by
  rw [stackAddress, step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

theorem generator_args (s : Cpu) (live : s.ms = none) :
    execute prepareGenerator s =
      { s with
        regs := (s.regs.set .rdi (s.regs.get .rsp + 32#64)).set .rsi 7#64,
        rip := s.rip + 10#64} := by
  simp only [prepareGenerator, execute, List.foldl_cons, List.foldl_nil]
  rw [stack_address_effect s .rdi 32 5 live]
  simp (config := {decide := true}) [step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, BitVec.add_assoc]
  rfl

theorem power_args (s : Cpu) (live : s.ms = none) :
    execute preparePower s =
      { s with
        regs := ((s.regs.set .rdi (s.regs.get .rsp + 32#64)).set .rsi
        (s.regs.get .rsp + 32#64)).set .rdx (s.regs.get .rsp),
        rip := s.rip + 14#64} := by
  simp only [preparePower, execute, List.foldl_cons, List.foldl_nil]
  rw [stack_address_effect s .rdi 32 5 live]
  rw [stack_address_effect _ .rsi 32 5 (by exact live)]
  rw [stack_address_effect _ .rdx 0 4 (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]

theorem call_effect (s : Cpu) (relative : Int) (site : Nat) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + BitVec.ofInt 64 (relative - site - 5)) = true) :
    step (nearCall relative site) s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64),
        regs := s.regs.set .rsp (s.regs.get .rsp - 8#64),
        rip := s.rip + 5#64 + BitVec.ofInt 64 (relative - site - 5)} := by
  rw [nearCall, step_call_rel _ live target]
  rfl

theorem call_generator_effect {base : Val} {s : Cpu} (site : s.rip = base + 0x56#64)
    (live : s.ms = none) (target : canonical (fromU64Base base) = true) :
    execute (prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]) s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x65#64),
        regs := ((s.regs.set .rdi (s.regs.get .rsp + 32#64)).set .rsi 7#64).set .rsp
          (s.regs.get .rsp - 8#64),
        rip := fromU64Base base} := by
  rw [execute_append]
  let prepared := execute prepareGenerator s
  have pLive : prepared.ms = none := by
    dsimp only [prepared]
    rw [generator_args _ live]
    exact live
  have pRip : prepared.rip = base + 0x60#64 := by
    dsimp only [prepared]
    rw [generator_args _ live]
    change s.rip + 10#64 = _
    rw [site, BitVec.add_assoc]
    rfl
  have pTarget : prepared.rip + 5#64 + BitVec.ofInt 64 (x86FromU64Delta - x86FromU64Call - 5) =
      fromU64Base base := by
    rw [pRip, fromU64Base, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  change step (nearCall x86FromU64Delta x86FromU64Call) prepared = _
  rw [call_effect _ _ _ pLive (pTarget.symm ▸ target), pTarget]
  simp (config := {decide := true}) [prepared, generator_args _ live, Regs.get_set_ne,
    site, BitVec.add_assoc]

theorem call_power_effect {base : Val} {s : Cpu} (site : s.rip = base + 0x65#64)
    (live : s.ms = none) (target : canonical (powerBase base) = true) :
    execute (preparePower ++ [nearCall x86PowerDelta x86PowerCall]) s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x78#64),
        regs := (((s.regs.set .rdi (s.regs.get .rsp + 32#64)).set .rsi
          (s.regs.get .rsp + 32#64)).set .rdx (s.regs.get .rsp)).set .rsp (s.regs.get .rsp - 8#64),
        rip := powerBase base} := by
  rw [execute_append]
  let prepared := execute preparePower s
  have pLive : prepared.ms = none := by
    dsimp only [prepared]
    rw [power_args _ live]
    exact live
  have pRip : prepared.rip = base + 0x73#64 := by
    dsimp only [prepared]
    rw [power_args _ live]
    change s.rip + 14#64 = _
    rw [site, BitVec.add_assoc]
    rfl
  have pTarget : prepared.rip + 5#64 + BitVec.ofInt 64 (x86PowerDelta - x86PowerCall - 5) =
      powerBase base := by
    rw [pRip, powerBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  change step (nearCall x86PowerDelta x86PowerCall) prepared = _
  rw [call_effect _ _ _ pLive (pTarget.symm ▸ target), pTarget]
  simp (config := {decide := true}) [prepared, power_args _ live, Regs.get_set_ne,
    site, BitVec.add_assoc]

end Crypto.Kzg.RootsOfUnity.X86_64
