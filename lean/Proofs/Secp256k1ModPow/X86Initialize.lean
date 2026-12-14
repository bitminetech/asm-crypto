import Proofs.Secp256k1ModPow.X86ChildEntry

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrMul.X86_64 (codeSpan walk_pc)

private theorem counter_effect (s : Cpu) (live : s.ms = none) :
    step counterInit s = {s with regs := s.regs.set .r13 255#64, rip := s.rip + 6#64} := by
  simp [counterInit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, show Value.trunc .d 255#64 = 255#64 by decide +kernel]

def readyState (s : Cpu) : Cpu := step counterInit (copiedInputs s)

structure Initialized (s t : Cpu) : Prop where
  memory : t.mem = initializedMemory s
  pc : t.rip = s.rip + 80#64
  index : t.regs.get .r13 = 255#64
  live : t.ms = none
  retained : ∀ r, r ≠ .rax → r ≠ .r13 → t.regs.get r = s.regs.get r

set_option maxRecDepth 11000 in
set_option maxHeartbeats 5200000 in
theorem initialized_effect (s : Cpu) (live : s.ms = none) (apart : CopySeparation s) :
    Initialized s (readyState s) := by
  let copied := copiedInputs s
  have did := copied_effect s live apart
  have pc : copied.rip = s.rip + 74#64 := by
    have h := walk_pc s (copyBase ++ copyOne) (by decide +kernel) did.live
    have size : codeSpan (copyBase ++ copyOne) = 74 := by decide +kernel
    simpa only [size] using h
  unfold readyState
  rw [counter_effect copied did.live]
  refine ⟨did.memory, ?_, ?_, did.live, ?_⟩
  · change copied.rip + 6#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · change (copied.regs.set .r13 255#64).get .r13 = _
    exact Regs.get_set_same _ _ _
  · intro r scratch count
    exact (Regs.get_set_ne _ _ _ _ count.symm).trans (did.kept r scratch)

theorem enter_exec (s : Cpu) : execute enter s = readyState (opened s) := by
  rw [entry_split, execute_append, execute_append]
  rfl

end Crypto.Secp256k1.ModPow.X86_64
