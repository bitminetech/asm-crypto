import Proofs.BlsFpPow.RISCVStandardFrame
import Proofs.BlsFpPow.RISCVStandardProductResult
import Proofs.BlsFpPow.RISCVStandardCallPath

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.BlsFpNeg (Words)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.BlsFpMul.RISCV64.StandardCall (resultRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)

section
variable {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {d x y : Slot}
variable (args : ProductOperands c site s d x y)
include args

theorem product_preserves {answer : Words} (res : SerialResult (entryState base site s) (childOutput base site s) answer)
    (p : Addr) (child : ¬(childStack c.cpu).Contains p) (dest : ¬(slot c.cpu d).Contains p) :
    (childOutput base site s).mem.cells p = s.mem.cells p := by
  obtain ⟨stack, target, _, _, _⟩ := child_geometry c site args
  refine (result_preserves res (child_footprints c site args) p ?_ ?_).trans ?_
  · simpa only [stack] using child
  · simpa only [target] using dest
  · have layout (cpu : CPU) (link target : Addr) :
        ({ cpu.put 1#5 link with pc := target } : CPU).mem = cpu.mem := rfl
    exact congrArg (fun m => m.cells p) (layout s (returnAddress base site) (calleeBase base))

theorem product_keeps_lanes {answer : Words}
    (res : SerialResult (entryState base site s) (childOutput base site s) answer) :
    (childOutput base site s).reg 2#5 = s.reg 2#5 ∧
      (childOutput base site s).reg 9#5 = s.reg 9#5 ∧ (childOutput base site s).reg 18#5 = s.reg 18#5 ∧
      (childOutput base site s).reg 19#5 = s.reg 19#5 ∧ (childOutput base site s).reg 20#5 = s.reg 20#5 := by
  have keep (r : Reg) (present : r ∈ Crypto.Kzg.FrMul.RISCV64.saveRegs) (neq : r ≠ 1#5) :
      (childOutput base site s).reg r = s.reg r :=
    (result_saved res (child_footprints c site args) r present).trans (callee_reg base site s r neq)
  exact ⟨res.stack.trans (callee_reg base site s 2#5 (by decide)), keep _ (by decide) (by decide),
    keep _ (by decide) (by decide), keep _ (by decide) (by decide), keep _ (by decide) (by decide)⟩

omit args in
private theorem replay_keeps_read {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)} (r : Replay bytes base s ops events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction r with
  | nil => exact allowed
  | @step cpu out op tail events _ _ _ ih => exact ih ((op.memory_grants cpu p n).2 allowed)

set_option maxRecDepth 16000 in
theorem product_frame {events : List (List Access)} {answer : Words}
    (before : CallerFrame c s) (path : Replay Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) (entryState base site s)
      Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode events (childOutput base site s))
    (res : SerialResult (entryState base site s) (childOutput base site s) answer) :
    CallerFrame c (childOutput base site s) := by
  have lanes := product_keeps_lanes c site args res
  have layout (cpu : CPU) (link target : Addr) :
      ({ cpu.put 1#5 link with pc := target } : CPU).mem = cpu.mem := rfl
  have memory : (entryState base site s).mem = s.mem := layout s (returnAddress base site) (calleeBase base)
  refine ⟨⟨lanes.1.trans before.work.stack, ?_, ?_, ?_⟩,
    lanes.2.1.trans before.output, lanes.2.2.1.trans before.exponent, ?_⟩
  · intro p
    rw [Replay.keeps_perm path, memory]
    exact before.work.perms p
  · intro p n allowed
    apply replay_keeps_read path
    rw [memory]
    exact before.work.reads p n allowed
  · intro p outside
    have here : ¬(childStack c.cpu).Contains p :=
      fun h => outside (regionSlice_inside _ _ _ c.stack_valid (by change 80 ≤ 1008; decide) p h)
    have other : ¬(slot c.cpu d).Contains p := fun h => outside (slot_in_stack c d h)
    exact (product_preserves c site args res p here other).trans (before.work.external p outside)
  · intro p saved
    have scratch : ¬(childStack c.cpu).Contains p := fun h => child_saved_disjoint c p ⟨h, saved⟩
    have result : ¬(slot c.cpu d).Contains p := fun h => slot_saved_disjoint c d p ⟨h, saved⟩
    exact (product_preserves c site args res p scratch result).trans (before.saved p saved)

end
end Crypto.BlsFpPow.RISCV64.Standard
