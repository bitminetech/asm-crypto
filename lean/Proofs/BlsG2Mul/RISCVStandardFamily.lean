import Proofs.BlsG2Mul.RISCVStandardLinked
import Proofs.BlsG2Add.RISCVOriginal
import Proofs.BlsG2Add.RISCVDoubling
import Proofs.BlsG2Add.RISCVCall
import Proofs.BlsG2Double.RISCVOriginal

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Mul.Standard.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.Keccak256 (decodeSequence instructionAt fetchBytes byteLength)
open Crypto.X25519.Invert.RISCV64 (Op)

abbrev ChildOp := Crypto.AES128CTR.RISCV64.Op
abbrev childDecode := Crypto.AES128CTR.RISCV64.decodeChunk
abbrev decodeChild (bytes : Array UInt8) := (childDecode bytes).map Op.core

def addAnchor (s : CPU) := {s with pc := addBase s.pc}
def doubleAnchor (s : CPU) := Crypto.BlsG2Add.RISCV64.doubleAnchor (addAnchor s)

theorem double_location (s : CPU) : (doubleAnchor s).pc = doubleBase s.pc := by
  change s.pc + BitVec.ofInt 64 Crypto.BlsG2MulProfileImage.riscvAddDelta +
    BitVec.ofInt 64 Crypto.BlsG2Add.riscvDoubleDelta = _
  rw [BitVec.add_assoc]
  rfl

inductive FullImage where
  | main
  | add (r : Crypto.BlsG2Add.RISCV64.Image)

def linkedAt (entry : CPU) : Images FullImage where
  bytes
    | .main => Crypto.BlsG2MulProfileImage.riscvInstructions
    | .add r => r.bytes
  address
    | .main => entry.pc
    | .add r => r.addr (addAnchor entry)
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk
    | .add _ => decodeChild

private def liftSite (p : Nat × ChildOp) : Nat × Op := (p.1, .core p.2)

private theorem scan_child (bytes : List (Array UInt8)) (limit start : Nat) :
    decodeSequence decodeChild Op.width limit start bytes =
      (decodeSequence childDecode Crypto.AES128CTR.RISCV64.Op.width limit start bytes).map (List.map liftSite) := by
  induction bytes generalizing start with
  | nil => by_cases h : start = limit <;> simp [decodeSequence, decodeChild, h]
  | cons chunk rest ih =>
    cases h : childDecode chunk with
    | none => simp [decodeSequence, decodeChild, h]
    | some op =>
      by_cases width : 0 < op.width ∧ op.width = chunk.size
      · have nonempty : 0 < chunk.size := width.2 ▸ width.1
        simp [decodeSequence, decodeChild, h, guard, bind, pure, Op.width, width, nonempty,
          ih, liftSite, Option.map]
        cases decodeSequence childDecode Crypto.AES128CTR.RISCV64.Op.width limit (start + chunk.size) rest <;> rfl
      · simp [decodeSequence, decodeChild, h, guard, bind, pure, Op.width, width, failure]

private theorem child_site (bytes : List (Array UInt8)) (off : Nat) :
    instructionAt (decodeSequence decodeChild Op.width (byteLength bytes) 0 bytes) off =
      (Crypto.P256.ModAdd.RISCV64.Linked.decodeAt bytes off).map Op.core := by
  unfold Crypto.P256.ModAdd.RISCV64.Linked.decodeAt
  rw [scan_child]
  unfold instructionAt
  cases decodeSequence childDecode Crypto.AES128CTR.RISCV64.Op.width (byteLength bytes) 0 bytes with
  | none => rfl
  | some ops =>
    change ((ops.map liftSite).find? (fun p => p.1 == off)).bind (some ∘ Prod.snd) =
      ((ops.find? (fun p => p.1 == off)).bind (some ∘ Prod.snd)).map Op.core
    rw [List.find?_map]
    change ((ops.find? (fun p => p.1 == off)).map liftSite).bind _ =
      ((ops.find? (fun p => p.1 == off)).bind _).map _
    cases ops.find? (fun p => p.1 == off) <;> rfl

private theorem child_fetch {base : CPU} {r : FullImage} {bytes : List (Array UInt8)} {p : Addr}
    (known : (linkedAt base).decoder r = decodeChild)
    (size : (linkedAt base).bytes r = bytes)
    (location : (linkedAt base).address r = p)
    {s : CPU} {op : ChildOp} (fetched : Crypto.P256.ModAdd.RISCV64.Linked.fetch bytes p s = some op) :
    (linkedAt base).fetch r s = some (.core op) := by
  have indexed : (linkedAt base).decode r (s.pc - (linkedAt base).address r).toNat =
      (Crypto.P256.ModAdd.RISCV64.Linked.decodeAt bytes (s.pc - p).toNat).map Op.core := by
    unfold Images.decode
    rw [known, size, location, child_site]
  unfold Images.fetch
  rw [indexed, known]
  unfold Crypto.P256.ModAdd.RISCV64.Linked.fetch at fetched
  cases expected : Crypto.P256.ModAdd.RISCV64.Linked.decodeAt bytes (s.pc - p).toNat with
  | none =>
    rw [expected] at fetched
    contradiction
  | some opAt =>
    rw [expected] at fetched
    change (childDecode (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) s.pc opAt.width)).map Op.core =
      some (.core op)
    exact congrArg (Option.map Op.core) fetched

theorem double_image_addr {a b : CPU} (pc : a.pc = b.pc) (image : BlsG2Double.RISCV64.Image) :
    image.addr a = image.addr b := by
  cases image with
  | wrapper => exact pc
  | addition i | subtract i | multiply i | square i =>
    cases i <;> simp only [BlsG2Double.RISCV64.Image.addr, BlsG2Double.RISCV64.anchor,
      BlsFp2MulStandard.RISCV64.Image.addr, BlsFp2SquareStandard.RISCV64.Image.addr,
      BlsFp2AddStandard.RISCV64.ImageId.addr, BlsFp2SubStandard.RISCV64.ImageId.addr, pc]

theorem add_image_addr {a b : CPU} (pc : a.pc = b.pc) (image : BlsG2Add.RISCV64.Image) :
    image.addr a = image.addr b := by
  cases image with
  | wrapper => exact pc
  | child i =>
    apply double_image_addr
    simp only [BlsG2Add.RISCV64.doubleAnchor,pc]

theorem embed_main {entry curr out : CPU} {events}
    (path : Replay (imagesAt entry) curr events out) :
    Replay (linkedAt entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @step before after image op remaining fetched rights rest ih =>
    cases image
    exact Replay.step (images := linkedAt entry) (r := FullImage.main) (op := op) fetched rights ih

theorem embed_add {entry childStart curr out : CPU} {events}
    (start : childStart.pc = addBase entry.pc)
    (path : Crypto.BlsG2Add.RISCV64.Path childStart curr events out) :
    Replay (linkedAt entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @segment before middle final e es image segment tail ih =>
    have addr : image.addr childStart =
        (linkedAt entry).address (.add image) := add_image_addr (b := addAnchor entry) start image
    have one : Replay (linkedAt entry) before e middle := by
      induction segment with
      | nil => exact .nil _
      | @step before out op remaining fetched rights rest subih =>
        exact Replay.step (images := linkedAt entry) (r := FullImage.add image) (op := Op.core op)
          (child_fetch (base := entry) (r := FullImage.add image) rfl rfl addr.symm fetched) rights (subih tail ih)
    exact one.append ih


theorem embed_double {entry childStart curr out : CPU} {events}
    (start : childStart.pc = doubleBase entry.pc)
    (path : BlsG2Double.RISCV64.Path childStart curr events out) :
    Replay (linkedAt entry) curr events out := by
  have same := double_image_addr (start.trans (double_location entry).symm)
  have shift : BlsG2Double.RISCV64.Path (doubleAnchor entry) curr events out := by
    induction path with
    | nil => exact .nil _
    | segment i first _ ih =>
      rw [same i] at first
      exact .segment i first ih
  exact embed_add (childStart := addAnchor entry) rfl (BlsG2Add.RISCV64.lift_child shift)

#print axioms embed_double
#print axioms embed_add
#print axioms embed_main
end Crypto.BlsG2Mul.Standard.RISCV64
