import Proofs.Ed25519FeMul.X86Program
import Proofs.X25519Mul.X86Serial
import Proofs.Ed25519FeMul.ExactArithmetic

namespace Crypto.Ed25519.FeMul.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (step_move)

theorem permutation_facts (s : Cpu) (live : s.ms = none) :
    let t := execute argumentPermutation s
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧
    t.regs.get .rdi = s.regs.get .rdx ∧ t.regs.get .rsi = s.regs.get .rdi ∧
    t.regs.get .rdx = s.regs.get .rsi := by
  simp only [argumentPermutation, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [step_move, live, Regs.get_set_ne, Regs.get_set_same]

private theorem reserve_permutation (s : Cpu) (live : s.ms = none) :
    execute ([Crypto.X25519.Mul.X86_64.reserve] ++ argumentPermutation) s =
      execute (argumentPermutation ++ [Crypto.X25519.Mul.X86_64.reserve]) s := by
  simp (config := {decide := true}) [argumentPermutation, execute, Crypto.X25519.Mul.X86_64.reserve_effect,
    step_move, live, Crypto.X25519.Mul.X86_64.stackBase, Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, Regs.set, Regs.get]

def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

private theorem zero_status (s : Cpu) (live : s.ms = none) :
    let t := step zeroStatus s
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rax = 0 := by
  dsimp only
  rw [zeroStatus, step_xor_reg_reg .d _ _ live]
  simp (config := {decide := true}) [live, Regs.get_set_ne, Regs.get_set_same, Value.writeView, Value.trunc]

theorem status_exit (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 72#64)) = true) :
    let t := execute ([zeroStatus] ++ Crypto.X25519.Mul.X86_64.exit) s
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp + 72#64 + 8#64 ∧
      t.regs.get .rax = 0 ∧ t.rip = s.mem.readSize .q (s.regs.get .rsp + 72#64) := by
  obtain ⟨mem, active, sp, status⟩ := zero_status s live
  let a := step zeroStatus s
  let b := step Crypto.X25519.Mul.X86_64.restore a
  have restored := Crypto.X25519.Mul.X86_64.restore_effect a active
  have bMem : b.mem = s.mem := by rw [show b = step _ a from rfl, restored]; exact mem
  have bSP : b.regs.get .rsp = s.regs.get .rsp + 72#64 := by
    rw [show b = step _ a from rfl, restored]
    simp (config := {decide := true}) [Regs.get_set_same, sp]; bv_omega
  have bRax : b.regs.get .rax = 0 := by
    rw [show b = step _ a from rfl, restored]
    simpa (config := {decide := true}) [Regs.get_set_ne] using status
  have bLive : b.ms = none := by rw [show b = step _ a from rfl, restored]; exact active
  have bTarget : canonical (b.mem.readSize .q (b.regs.get .rsp)) = true := by rw [bMem, bSP]; exact target
  have stopped : b.stopped = false := by simp [Cpu.stopped, bLive]
  change let t := step Crypto.ChaCha20.X86_64.returnInstr b
    t.mem = _ ∧ t.ms = _ ∧ t.regs.get .rsp = _ ∧ t.regs.get .rax = _ ∧ t.rip = _
  rw [Crypto.ChaCha20.X86_64.return_effect b stopped bTarget]
  simp (config := {decide := true}) [bMem, bSP, bRax, bLive, Regs.get_set_ne, Regs.get_set_same]

end Crypto.Ed25519.FeMul.X86_64
