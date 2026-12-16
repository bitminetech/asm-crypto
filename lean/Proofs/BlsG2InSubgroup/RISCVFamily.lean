import Proofs.BlsG2InSubgroup.RISCVArgs
import Proofs.BlsG2MulNegX.RISCVFamily

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64

abbrev Trace := List (List Crypto.RISCV64.Access)
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64.Linked (Images Replay)
open Crypto.BlsG2MulNegX.RISCV64 (negBase fpAnchor mulAnchor)
open Crypto.BlsG2Mul.Standard.RISCV64 (addAnchor doubleAnchor)

def target (base : Addr) (k : Callee) := base + BitVec.ofInt 64 (delta k)

def anchor (s : CPU) := {s with pc := target s.pc .signed}
def arithmetic (s : CPU) := mulAnchor (anchor s)

inductive FullImage where
  | main
  | child (i : BlsG2MulNegX.RISCV64.FullImage)

def linkedAt (entry : CPU) : Images FullImage where
  bytes
    | .main => riscvInstructions
    | .child i => (BlsG2MulNegX.RISCV64.linkedAt (anchor entry)).bytes i
  address
    | .main => entry.pc
    | .child i => (BlsG2MulNegX.RISCV64.linkedAt (anchor entry)).address i
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk
    | .child i => (BlsG2MulNegX.RISCV64.linkedAt (anchor entry)).decoder i

theorem signed_addr {a b : CPU} (pc : a.pc = b.pc) (i : BlsG2MulNegX.RISCV64.FullImage) :
    (BlsG2MulNegX.RISCV64.linkedAt a).address i =
    (BlsG2MulNegX.RISCV64.linkedAt b).address i := by
  cases i with
  | main => exact pc
  | mul j => exact BlsG2MulNegX.RISCV64.mul_image_addr (a := mulAnchor a) (b := mulAnchor b) (congrArg BlsG2MulNegX.RISCV64.mulBase pc) j
  | neg => exact congrArg negBase pc
  | fp j =>
    exact BlsG2MulNegX.RISCV64.fp_image_addr (a := fpAnchor a) (b := fpAnchor b)
      (congrArg BlsG2Neg.RISCV64.calleeBase (congrArg negBase pc)) j

theorem embed_main {entry curr out : CPU} {events}
    (path : Replay (imagesAt entry) curr events out) :
    Replay (linkedAt entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @step before after image op remaining fetched rights rest ih =>
    cases image
    exact Replay.step (images := linkedAt entry) (r := FullImage.main) (op := op) fetched rights ih

theorem embed_signed {entry childStart curr out : CPU} {events}
    (start : childStart.pc = target entry.pc .signed)
    (path : Replay (BlsG2MulNegX.RISCV64.linkedAt childStart) curr events out) :
    Replay (linkedAt entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @step before after image op remaining fetched rights rest ih =>
    have addr := signed_addr (b := anchor entry) start image
    refine Replay.step (images := linkedAt entry) (r := FullImage.child image) (op := op) ?_ rights ih
    change (BlsG2MulNegX.RISCV64.linkedAt (anchor entry)).fetch image before = some op
    unfold Images.fetch Images.decode at fetched ⊢
    rw [← addr];exact fetched

theorem embed_arithmetic {entry curr out : CPU} {events}
    (path : Replay (BlsG2Mul.Standard.RISCV64.linkedAt (arithmetic entry)) curr events out) :
    Replay (linkedAt entry) curr events out :=
  embed_signed (childStart := anchor entry) rfl (BlsG2MulNegX.RISCV64.embed_mul (entry := anchor entry) (childStart := arithmetic entry) rfl path)

theorem neg_location (s : CPU) : negBase (anchor s).pc = target s.pc .neg := by
  unfold negBase anchor target
  simp only [BitVec.add_assoc]
  apply congrArg (s.pc + ·)
  decide +kernel

theorem add_location (s : CPU) : (addAnchor (arithmetic s)).pc = target s.pc .add := by
  change s.pc + BitVec.ofInt 64 (delta .signed) + BitVec.ofInt 64 Crypto.BlsG2MulNegXImage.riscvMulDelta +
    BitVec.ofInt 64 Crypto.BlsG2MulProfileImage.riscvAddDelta = s.pc + BitVec.ofInt 64 (delta .add)
  rw [BitVec.add_assoc, BitVec.add_assoc]
  apply congrArg (s.pc + ·)
  decide +kernel

theorem double_location (s : CPU) : (doubleAnchor (arithmetic s)).pc = target s.pc .double := by
  rw [BlsG2Mul.Standard.RISCV64.double_location]
  change s.pc + BitVec.ofInt 64 (delta .signed) + BitVec.ofInt 64 Crypto.BlsG2MulNegXImage.riscvMulDelta +
    BitVec.ofInt 64 Crypto.BlsG2MulProfileImage.riscvDoubleDelta = s.pc + BitVec.ofInt 64 (delta .double)
  rw [BitVec.add_assoc, BitVec.add_assoc]
  apply congrArg (s.pc + ·)
  decide +kernel

#print axioms embed_signed
end Crypto.BlsG2InSubgroup.RISCV64
