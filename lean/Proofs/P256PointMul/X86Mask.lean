import Proofs.P256PointMul.X86Control

namespace Crypto.P256.PointMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 15000
set_option maxHeartbeats 4500000

structure Masked (s t : Cpu) : Prop where
  mask : t.regs.get .rax = if (s.regs.get .rax).getLsbD 0 then -1#64 else 0#64
  cursor : t.regs.get .rcx = 0#64
  live : t.ms = none
  memory : t.mem = s.mem
  pc : t.rip = s.rip + 8#64
  keeps : ∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r

private theorem low_value (v : Val) : v &&& 1#64 = if v.getLsbD 0 then 1#64 else 0#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases v.getLsbD 0 <;> decide +kernel

private theorem unsigned_low (v : Val) : (v &&& Size.d.mask &&& 1#64) &&& Size.d.mask = v &&& 1#64 := by
  rw [BitVec.and_assoc (v &&& Size.d.mask), show 1#64 &&& Size.d.mask = 1#64 from rfl,
    BitVec.and_assoc, show Size.d.mask &&& 1#64 = 1#64 from rfl]

private abbrev view (s : Cpu) : Regs × Val × Mem × Option MsErr := (s.regs, s.rip, s.mem, s.ms)

private theorem mask_low (s : Cpu) (live : s.ms = none) :
    view (step maskLowBit s) = (s.regs.set .rax (s.regs.get .rax &&& 1#64), s.rip + 3#64, s.mem, none) := by
  simp [view, maskLowBit, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Value.trunc, BitVec.and_assoc,
    show 1#64 &&& Size.d.mask = 1#64 from rfl, show Size.d.mask &&& 1#64 = 1#64 from rfl]

private theorem negate_low (s : Cpu) (live : s.ms = none) :
    view (step negate s) = (s.regs.set .rax (-(s.regs.get .rax)), s.rip + 3#64, s.mem, none) := by
  simp [view, negate, step_neg_reg, Live, live, Operand.locked, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Crypto.HMACSHA256.X86_64.q_trunc,
    Flags.neg, Flags.subResult]

private theorem reset_low (s : Cpu) (live : s.ms = none) :
    view (step selectorReset s) = (s.regs.set .rcx 0#64, s.rip + 2#64, s.mem, none) := by
  simp [view, selectorReset, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked,
    Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.undefBit,
    Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc]

theorem mask_effect (s : Cpu) (live : s.ms = none) : Masked s (execute mask s) := by
  let low := step maskLowBit s
  let high := step negate low
  let out := step selectorReset high
  have a := mask_low s live
  have b := negate_low low (congrArg (fun p => p.2.2.2) a)
  have c := reset_low high (congrArg (fun p => p.2.2.2) b)
  have regs : out.regs = (s.regs.set .rax (-(s.regs.get .rax &&& 1#64))).set .rcx 0#64 := by
    have aa : low.regs = _ := congrArg Prod.fst a
    have bb : high.regs = _ := congrArg Prod.fst b
    have cc : out.regs = _ := congrArg Prod.fst c
    rw [cc, bb, aa, Regs.get_set_same, Regs.set_set_same]
  have pc : out.rip = s.rip + 8#64 := by
    have aa : low.rip = _ := congrArg (fun p => p.2.1) a
    have bb : high.rip = _ := congrArg (fun p => p.2.1) b
    have cc : out.rip = _ := congrArg (fun p => p.2.1) c
    rw [cc, bb, aa, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have memory : out.mem = s.mem := (congrArg (fun p => p.2.2.1) c).trans
    ((congrArg (fun p => p.2.2.1) b).trans (congrArg (fun p => p.2.2.1) a))
  rw [mask_exact]
  change Masked s out
  refine ⟨?_, ?_, congrArg (fun p => p.2.2.2) c, memory, pc, ?_⟩
  · rw [regs]
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, low_value]
    have signed (b : Bool) : -(if b then 1#64 else 0#64) = if b then -1#64 else 0#64 := by
      cases b <;> decide +kernel
    exact signed _

  · rw [regs, Regs.get_set_same]
  · intro r a b
    simp [regs, Regs.get_set_ne, Ne.symm a, Ne.symm b]

theorem mask_replay {base : Val} {a : Crypto.Baseline.Authority} {s : Cpu}
    (w : Work base a s) (pc : s.rip = base + 336#64) :
    LinkedReplay (family base) a s (parentTrace mask s) (execute mask s) :=
  fragment_replay local_checked.2.1 pc (w.code .main) (w.executable .main)
    (by
      rw [mask_exact]
      exact ⟨⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩,
        ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩,
        ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩, trivial⟩)
    (mask_effect s w.live).live

end Crypto.P256.PointMul.X86_64
