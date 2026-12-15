import Proofs.Secp256k1PointMul.X86Control

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)

private def decrement : Instr := ⟨.un .dec .q (.reg .r12), 3⟩
private def branch : Instr := ⟨.jcc .ns (-92#64), 2⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem taken (i : Fin 256) (flags : Flags) :
    Cc.ns.eval (Flags.dec .q (BitVec.ofNat 64 i.val) flags) = decide (0 < i.val) := by
  have same : ∀ j : Fin 256,
      Cc.ns.eval (Flags.dec .q (BitVec.ofNat 64 j.val) default) = decide (0 < j.val) := by decide +kernel
  exact same i

private theorem decrement_effect (s : Cpu) (live : s.ms = none) :
    step decrement s = {s with
      regs := s.regs.set .r12 (s.regs.get .r12 - 1#64)
      flags := Flags.dec .q (s.regs.get .r12) s.flags
      rip := s.rip + 3#64} := by
  simp [decrement, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.subResult]

structure LatchView (s t : Cpu) (i : Fin 256) : Prop where
  pc : t.rip = if 0 < i.val then s.rip - 87#64 else s.rip + 5#64
  index : t.regs.get .r12 = s.regs.get .r12 - 1#64
  frame : ∀ r, r ≠ .r12 → t.regs.get r = s.regs.get r
  memory : t.mem = s.mem
  live : t.ms = none

theorem latch_effect (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip - 87#64) = true) :
    LatchView s (execute latch s) i := by
  let t := step decrement s
  have effect := decrement_effect s live
  have pc : t.rip = s.rip + 3#64 := congrArg Cpu.rip effect
  have ok : t.ms = none := (congrArg Cpu.ms effect).trans live
  have jump : t.rip + 2#64 + (-92#64) = s.rip - 87#64 := by rw [pc]; bv_omega
  have flag : Cc.ns.eval t.flags = decide (0 < i.val) := by
    change Cc.ns.eval (step decrement s).flags = _
    rw [effect]
    change Cc.ns.eval (Flags.dec .q (s.regs.get .r12) s.flags) = _
    rw [counter]
    exact taken i s.flags
  rw [latch_exact]
  change LatchView s (step ⟨.jcc .ns (-92#64), 2⟩ t) i
  rw [step_jcc _ _ ok (by intro _; rw [jump]; exact target)]
  have mem : t.mem = s.mem := by
    change (step decrement s).mem = _
    rw [effect]
  refine ⟨?_, ?_, ?_, mem, ok⟩
  · change (if Cc.ns.eval t.flags then t.rip + 2#64 + (-92#64) else t.rip + 2#64) = _
    rw [flag, jump, pc, BitVec.add_assoc]
    by_cases more : 0 < i.val <;> simp [more]
  · change (step decrement s).regs.get .r12 = _
    rw [effect]
    simp [Regs.get_set_same]
  · intro r other
    change (step decrement s).regs.get r = _
    rw [effect]
    simp [Regs.get_set_ne, Ne.symm other]

theorem latch_replay {base : Val} {a : Crypto.Baseline.Authority} {s : Cpu}
    (w : Work base a s) (pc : s.rip = base + 373#64) (i : Fin 256)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    LinkedReplay (family base) a s (parentTrace latch s) (execute latch s) := by
  have canon : canonical (s.rip - 87#64) = true := by
    rw [pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact w.addr 286 (by decide)
  apply fragment_replay local_checked.2.2.2 pc (w.code .main) (w.executable .main) _
    (latch_effect s i w.live counter canon).live
  rw [latch_exact]
  exact ⟨⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩,
    ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩, trivial⟩

end Crypto.Secp256k1.PointMul.X86_64
