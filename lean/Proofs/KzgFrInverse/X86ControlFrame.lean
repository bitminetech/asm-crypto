import Proofs.KzgFrInverse.X86RoundResources

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.X25519.Invert.X86_64 (decrement decrement_effect)

theorem table_prefix_keeps (s : Cpu) (r : GPR) (count : GPR.rcx ≠ r) (value : GPR.rax ≠ r)
    (live : s.ms = none) : (execute exponentPrefix s).regs.get r = s.regs.get r := by
  let u := step (move .rcx .r12) s
  let v := step selectLimb u
  let w := step tableLoad v
  have first := move_effect s .rcx .r12 live
  have active : u.ms = none := (congrArg Cpu.ms first).trans live
  have next := select_limb_effect u active
  have alive : v.ms = none := next.2.2.2.2.2
  have still : v.regs.get r = u.regs.get r := by
    simp (config := {decide := true}) [v, selectLimb, step, Cpu.stopped, active, Op.lockIllegal, Flags.shiftCount,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.trunc_q, Value.writeView_q, Regs.get_set_ne _ _ _ _ count]
  have third := load_effect v alive
  have ready : w.ms = none := (congrArg Cpu.ms third).trans alive
  change (step (move .rcx .r12) w).regs.get r = _
  rw [move_effect _ _ _ ready, Regs.get_set_ne _ _ _ _ count]
  change (step tableLoad v).regs.get r = _
  rw [third, Regs.get_set_ne _ _ _ _ value, still]
  change (step (move .rcx .r12) s).regs.get r = _
  rw [first, Regs.get_set_ne _ _ _ _ count]

theorem read_exponent_keeps (kind : TestKind) (s : Cpu) (r : GPR)
    (count : GPR.rcx ≠ r) (value : GPR.rax ≠ r) (live : s.ms = none)
    (i : Fin 256) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip + (22#64 + kind.displacement)) = true) :
    (readExponent kind s).regs.get r = s.regs.get r := by
  let t := execute exponentPrefix s
  have ready := exponent_prefix s i live index
  have dest : t.rip + (7#64 + kind.displacement) = s.rip + (22#64 + kind.displacement) := by
    change (execute exponentPrefix s).rip + _ = _
    rw [ready.1, BitVec.add_assoc, ← BitVec.add_assoc (15#64)]
    rfl
  exact (after_test_keeps kind t r value ready.2.2.2.1 (dest.symm ▸ target)).trans
    (table_prefix_keeps s r count value live)

theorem latch_keeps (kind : TestKind) (s : Cpu) (r : GPR) (outside : GPR.r12 ≠ r) (live : s.ms = none)
    (target : canonical (s.rip + (6#64 + kind.latchDisplacement)) = true) :
    (latchState kind s).regs.get r = s.regs.get r := by
  let t := step decrement s
  have state := decrement_effect s live
  have legal : canonical (t.rip + 2#64 + kind.latchDisplacement) = true := by
    have timing : t.rip = s.rip + 4#64 := congrArg Cpu.rip state
    rw [timing, BitVec.add_assoc, BitVec.add_assoc s.rip (4#64), ← BitVec.add_assoc (4#64)]
    exact target
  have ready : t.ms = none := (congrArg Cpu.ms state).trans live
  unfold latchState
  rw [step_jcc _ _ ready (fun _ => legal)]
  change (step decrement s).regs.get r = _
  rw [state, Regs.get_set_ne _ _ _ _ outside]

end Crypto.Kzg.FrInverse.X86_64
