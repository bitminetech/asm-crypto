import Proofs.BlsPsi2.RISCVScaleReplay

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)
open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)

private theorem reduced_output (what : Crypto.BlsG2Neg.Point) :
    Crypto.BlsFp6Mul.reduced (Crypto.BlsG2Affine.reference what).1 := by
  unfold Crypto.BlsG2Affine.reference
  let p := (Crypto.BlsG2Affine.decode what).toAffine.1
  exact ⟨p.c0.lt,p.c1.lt⟩

theorem output_first {base : Addr} {c : Invocation base} {s : CPU}
    (result : Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) s) :
    (Crypto.BlsFp6Neg.readFp2 s.mem (scratch c.cpu).base).canonical := by
  let e := affine_entry c
  have val := congrArg Prod.fst result.value
  have address : (Crypto.BlsG2Affine.RISCV64.layout (affineCall c).cpu).outputBase = (scratch c.cpu).base := e.output
  change ((Crypto.BlsFpMul.RISCV64.readLimbs s.mem
    ((Crypto.BlsG2Affine.RISCV64.layout (affineCall c).cpu).outputBase+0#64)).value,
      (Crypto.BlsFpMul.RISCV64.readLimbs s.mem
        ((Crypto.BlsG2Affine.RISCV64.layout (affineCall c).cpu).outputBase+0#64+48#64)).value) = _ at val
  rw [address,BitVec.add_zero] at val
  have h := reduced_output (Crypto.BlsG2Affine.RISCV64.inputPoint (affineCall c).cpu)
  change Crypto.BlsFp6Mul.reduced ((Crypto.BlsFpMul.RISCV64.readLimbs s.mem (scratch c.cpu).base).value,
    (Crypto.BlsFpMul.RISCV64.readLimbs s.mem ((scratch c.cpu).base+48#64)).value)
  rw [val]
  exact h

theorem scale_after_affine {base : Addr} {c : Invocation base} {s : CPU} {events}
    (path : Crypto.BlsG2Affine.RISCV64.Native (affineCall c) (affineCPU c.cpu) events s)
    (result : Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) s) :
    ∃ out, ScaleResult c (scaleCPU s) out (Crypto.BlsFp2MulFpStandard.RISCV64.trace (scaleView (scaleCPU s))) := by
  have entry := (scale_setup path result).2
  apply scale_run entry
  rw [entry.mem]
  exact output_first result

private theorem placement_scale {base : Addr} {c : Invocation base} {s t : CPU}
    (e : ScaleEntry c s t) : Crypto.BlsFp2MulFpStandard.RISCV64.Placed (scaleView t) t := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [scale_image_address (origin := c.cpu) e.pc]
    exact e.ctx.mapped.loaded (.scale i)
  · intro i
    rw [scale_image_address (origin := c.cpu) e.pc]
    exact (e.ctx.mapped.sail (.scale i)).executable
  · intro i
    rw [scale_image_address (origin := c.cpu) e.pc]
    exact (e.ctx.mapped.grants (.scale i)).align

theorem scale_retire {base : Addr} {c : Invocation base} {s t out initial : CPU} {events}
    (e : ScaleEntry c s t) (result : ScaleResult c t out events)
    (env : MemorySchedule (scope base c.cpu).protected) (tick : Nat)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1)
    (agree : BorrowAgreement (scope base c.cpu).protected t initial)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m initial) :
    ∃ final actual, SailRun env tick m initial events final actual ∧ StateAgrees final actual ∧
      SystemRegistersAgree m final ∧ BorrowAgreement (scope base c.cpu).protected out actual := by
  have code : Crypto.BlsFp2MulFpStandard.RISCV64.HoldsImage (scaleView t) (scope base c.cpu) := by
    refine ⟨fun i off fits => ?_⟩
    rw [scale_image_address (origin := c.cpu) e.pc]
    exact image_held c (.scale i) off fits
  have rights := result.circuit.borrowed_accesses e.ctx.authority
  obtain ⟨actual,scheduled,agreeAfter⟩ :=
    result.circuit.scheduled env tick (placement_scale e) code agree rights
  have placement : Crypto.BlsFp2MulFpStandard.RISCV64.SailPlacement (scaleView t) (scope base c.cpu) := by
    refine ⟨code,fun i => ?_,ram⟩
    rw [scale_image_address (origin := c.cpu) e.pc]
    exact (e.ctx.mapped.sail (.scale i)).window
  obtain ⟨final,positive,outAgree,platform⟩ := scheduled.to_sail placement rights board state
  exact ⟨final,actual,positive,outAgree,platform,agreeAfter⟩

end Crypto.BlsPsi2.RISCV64
