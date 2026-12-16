import Proofs.KzgBatchInverse.ARMRegisters
import Proofs.KzgFft.ARMRuntime
set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Bls (Fr)

structure AtField (c : Context) (s : State) (i : Coords) (op : Field) : Prop where
  ready : Ready c s
  index : op.Legal i c.req.n
  pc : s.pc = receiver c.base op
  stack : s.sp = c.frame.low
  ret : s.readReg64 .lr = link c.base op
  live : s.status = .Running
  left : s.readReg64 .x0 = (op.left c.req c.frame i).base
  right : s.readReg64 .x1 = (op.right c.req c.frame i).base
  dest : s.readReg64 .x2 = (op.dest c.req c.frame i).base

variable {c : Context} {s : State} {i : Coords} {op : Field}

theorem AtField.blocks (h : AtField c s i op) :
    Triple c.req c.frame ⟨s.readReg64 .x0,32⟩ ⟨s.readReg64 .x1,32⟩ ⟨s.readReg64 .x2,32⟩ := by
  rw [h.left,h.right,h.dest]
  apply triple (op := op) h.ready.layout h.index <;> cases op <;> rfl

theorem AtField.inputs (h : AtField c s i op) {x y : Fr}
    (a : Inputs c.req c.frame i op (view s) x y) :
    residue (view s) (s.readReg64 .x0) = FrInverse.encodeValue x ∧
    residue (view s) (s.readReg64 .x1) = FrInverse.encodeValue y := by
  rw [h.left,h.right]
  exact ⟨a.left,a.right⟩

theorem AtField.aligned (h : AtField c s i op) : s.spAligned = true := by
  apply beq_iff_eq.mpr
  rw [h.stack]
  exact BatchInverse.ARM64.mask_of_aligned _ h.ready.layout.stack

theorem AtField.multiply (h : AtField c s i op) (target : s.pc = c.mul) :
    Multiply.Support c.req c.frame c.mul s := by
  have ready := h.ready
  exact ⟨ready.layout,target,h.stack,h.live,h.aligned,by rw [h.ret];exact ready.link_aligned _,
    ready.mulCode,ready.product.valid,ready.product.away,ready.constants.away,
    ⟨ready.constants.valid,ready.poolRead⟩,ready.poolAligned,ready.modulusMatches,ready.inverseMatches,
    ready.read,ready.product.frozen,ready.constants.frozen,ready.write⟩

end Crypto.Kzg.Fft.ARM64
