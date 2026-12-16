import Proofs.KzgEvaluate.ARMFinalize
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow.ARM64 (baseRegion exponentRegion resultRegion scratchRegion)
abbrev Context.powBase (c : Context) := BatchInverse.ARM64.Inversion.powerAt c.inv

theorem Context.power_target (c : Context) : receiver c.base .power = c.powBase := by
  simp only [Context.powBase,BatchInverse.ARM64.Inversion.powerAt,
    FrInverse.Qualified.ARM64.power,Context.inv,Context.child,batchBase,
    BatchInverse.ARM64.receiver,receiver,BitVec.add_assoc]
  rfl

theorem Launch.powSrc (h : Launch c .power s t) : baseRegion t = c.req.point := by
  rw [baseRegion,h.left,first,h.start.regs.point];rfl

theorem Launch.powExp (h : Launch c .power s t) : exponentRegion t = acc c.frame := by
  rw [exponentRegion,h.right,second,h.start.regs.stack];rfl

theorem Launch.powOut (h : Launch c .power s t) : resultRegion t = temp c.frame := by
  rw [resultRegion,h.dest,third,h.start.regs.stack];rfl

theorem Launch.powScratch (h : Launch c .power s t) : Scratch c.frame (scratchRegion t) := by
  rw [scratchRegion,h.stack]
  exact Scratch.slice h.active.ready.layout.good (below := 192) (Nat.le_refl _) (by change 192 ≤ 464;decide)

theorem Launch.powInput (h : Launch c .power s t) (v : PowerInput c.req c.frame (view s) x) :
    PowerInput c.req c.frame (view t) x := by
  have l := h.active.ready.layout
  have pt := (l.inputs (i := 0) (by decide)).1
  exact ⟨(scalar_same pt.valid rfl (fun p hp => h.store p (fun hit => pt.above p ⟨hp,hit⟩))).trans v.input,
    (scalar_same l.accumulator.valid rfl (fun p hp => h.store p (fun hit =>
      l.accumulator.above p ⟨hp,hit⟩))).trans v.exponent⟩

theorem Launch.powShared (h : Launch c .power s t) {p : Address}
    (hit : (scratchRegion t).Contains p ∨ (resultRegion t).Contains p) :
    c.frame.area.Contains p ∧ ¬(baseRegion t).Contains p ∧ ¬(exponentRegion t).Contains p := by
  have l := h.active.ready.layout
  have pt := (l.inputs (i := 0) (by decide)).1
  rw [h.powOut] at hit
  rw [h.powSrc,h.powExp]
  rcases hit with h₁ | h₂
  · have below := h.powScratch.inside p h₁
    exact ⟨l.child p below,fun e => pt.above p ⟨e,below⟩,fun e => l.accumulator.above p ⟨e,below⟩⟩
  · exact ⟨l.good.blocks.2.2.2.1 p h₂,fun e => (l.locals (a := c.req.point)
      (fun _ hp => .inl (.inl hp))).1 p ⟨h₂,e⟩,fun e => l.split p ⟨h₂,e⟩⟩

theorem Launch.powDistinct (h : Launch c .power s t) : (scratchRegion t).Disjoint (resultRegion t) := by
  rw [h.powOut]
  exact fun p hp => h.active.ready.layout.temporary.above p ⟨hp.2,h.powScratch.inside p hp.1⟩

end Crypto.Kzg.Evaluate.ARM64
