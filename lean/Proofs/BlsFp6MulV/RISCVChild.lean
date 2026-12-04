import Proofs.BlsFp6MulV.RISCVBoundary

namespace Crypto.BlsFp6MulV.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

attribute [local irreducible] child

structure ChildExecution (s : CPU) : Prop where
  path : Path s (child s) (Crypto.BlsFp2MulNr.RISCV64.observation (child s)) (afterChild s)
  result : readFp2 (afterChild s).mem (temporary s) = Crypto.BlsFp2MulNr.multiplyNonresidue (readFp6 s.mem (input s)).c2
  returns : (afterChild s).pc = s.pc + 42#64
  stack : (afterChild s).reg 2#5 = temporary s
  dst : (afterChild s).reg 9#5 = output s
  src : (afterChild s).reg 18#5 = input s
  outside : ∀ addr, ¬(innerStack s).Contains addr → ¬(localResult s).Contains addr →
    (afterChild s).mem.cells addr = (frameMemory s).cells addr

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem child_effect (s : CPU) (b : Boundary s) (p : Entered s)
    (placed : Placed s (child s)) (allowed : Permissions s (child s)) : ChildExecution s := by
  let t := child s
  have ready := nested_boundary s b p
  have inner : Crypto.BlsFp2MulNr.RISCV64.Placed t t :=
    ⟨fun image => placed.image (.child image), fun image => placed.exec (.child image),
      fun image => placed.even (.child image)⟩
  have path := Crypto.BlsFp2MulNr.RISCV64.run t ready inner (nested_permissions s p allowed)
  have sub := Crypto.BlsFp2MulNr.RISCV64.subtract_effect t ready
  have add := Crypto.BlsFp2MulNr.RISCV64.add_effect t ready sub
  have copied := Crypto.BlsFp2MulNr.RISCV64.copy_effect t ready (Crypto.BlsFp2MulNr.RISCV64.ready_copy t add)
  have abi := Crypto.BlsFp2MulNr.RISCV64.serial_abi t ready add copied
  have target := congrArg Crypto.Baseline.Region.base (child_result s p)
  change Crypto.BlsFp2MulNr.RISCV64.output t = (localResult s).base at target
  rw [local_base] at target
  have temp : (child s).reg 2#5 = temporary s := (child_reg s 2#5 (by decide)).trans p.stack
  refine ⟨?_, ?_, abi.returns.trans (child_link s p), abi.stack.trans temp, ?_, ?_, ?_⟩
  · rw [afterChild]
    exact lift_child path
  · rw [afterChild, abi.memory, ← target]
    exact (Crypto.BlsFp2MulNr.RISCV64.result_words t ready add copied).trans
      (congrArg Crypto.BlsFp2MulNr.multiplyNonresidue (child_inputs s b p))
  · exact (abi.saved 2).trans ((child_reg s 9#5 (by decide)).trans p.dstSaved)
  · exact (abi.saved 3).trans ((child_reg s 18#5 (by decide)).trans p.srcSaved)
  · intro addr outsideStack outsideResult
    have avoid (h : (Crypto.BlsFp2MulNr.RISCV64.stack t).Contains addr) : False := by
      rw [child_stack s p] at h
      exact outsideStack h
    let nested := Crypto.BlsFp2MulNr.RISCV64.frame t
    have valid : nested.Valid :=
      slice_valid _ 48 112 ready.stackValid (by change 48+112 ≤ 160; decide) (by decide)
    have distant := caller_outside_delta _ valid addr
      (fun h => avoid (slice_inside _ 48 112 ready.stackValid (by change 48+112 ≤ 160; decide) (by decide) _ h))
    change 112 ≤ (addr - (Crypto.BlsFp2MulNr.RISCV64.frame t).base).toNat at distant
    rw [Crypto.BlsFp2MulNr.RISCV64.frame_addr] at distant
    have noTemp : ¬(Crypto.BlsFp2MulNr.RISCV64.field (Crypto.BlsFp2MulNr.RISCV64.temporary t)).Contains addr :=
      fun h => by
        have held : (Crypto.BlsFp2MulNr.RISCV64.scratch t).Contains addr :=
          (Crypto.BlsFp2MulNr.RISCV64.scratch_eq t).symm ▸ h
        exact avoid (slice_inside _ 0 48 ready.stackValid (by change 0+48 ≤ 160; decide) (by decide) _ held)
    have noResult : ¬(Crypto.BlsFp2MulNr.RISCV64.destination t).Contains addr := by
      rw [child_result s p]; exact outsideResult
    rw [afterChild, abi.memory, Crypto.BlsFp2MulNr.RISCV64.copy_outside t ready add copied addr noTemp noResult]
    exact (writeWords_outside t.mem _ _ 13 addr (by omega)).trans
      (congrArg (fun m : Arm64.Memory => m.cells addr) (child_mem s p))

end Crypto.BlsFp6MulV.RISCV64
