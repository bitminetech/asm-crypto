import Proofs.BlsG2MulNegX.RISCVBlocks
import Proofs.BlsG2Mul.RISCVStandardEqual
import Proofs.BlsG2Neg.RISCV64Equal

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2MulNegX.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.Keccak256 (decodeSequence instructionAt fetchBytes byteLength)
open Crypto.X25519.Invert.RISCV64 (Op)

abbrev ChildOp := Crypto.AES128CTR.RISCV64.Op
abbrev childDecode := Crypto.AES128CTR.RISCV64.decodeChunk
abbrev decodeChild (bytes : Array UInt8) := (childDecode bytes).map Op.core

abbrev PolyOp := Crypto.Poly1305.RISCV64.Op
abbrev polyDecode := Crypto.Poly1305.RISCV64.decodeChunk
abbrev fromPoly (op : PolyOp) : Op := .core (.core op)
abbrev decodePoly (bytes : Array UInt8) := (polyDecode bytes).map fromPoly

def mulAnchor (s : CPU) := {s with pc := mulBase s.pc}
def negAnchor (s : CPU) := {s with pc := negBase s.pc}
def fpAnchor (s : CPU) := {s with pc := BlsG2Neg.RISCV64.calleeBase (negBase s.pc)}

inductive FullImage where
  | main
  | mul (r : BlsG2Mul.Standard.RISCV64.FullImage)
  | neg
  | fp (r : BlsFp2NegStandard.RISCV64.Image)

def linkedAt (entry : CPU) : Images FullImage where
  bytes
    | .main => BlsG2MulNegXImage.riscvInstructions
    | .mul i => (BlsG2Mul.Standard.RISCV64.linkedAt (mulAnchor entry)).bytes i
    | .neg => BlsG2Neg.riscvInstructions
    | .fp i => i.bytes
  address
    | .main => entry.pc
    | .mul i => (BlsG2Mul.Standard.RISCV64.linkedAt (mulAnchor entry)).address i
    | .neg => negBase entry.pc
    | .fp i => i.addr (fpAnchor entry)
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk
    | .mul i => (BlsG2Mul.Standard.RISCV64.linkedAt (mulAnchor entry)).decoder i
    | .neg => decodePoly
    | .fp _ => decodeChild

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

private def liftPolySite (p : Nat × PolyOp) : Nat × Op := (p.1, fromPoly p.2)

private theorem scan_poly (bytes : List (Array UInt8)) (limit start : Nat) :
    decodeSequence decodePoly Op.width limit start bytes =
      (decodeSequence polyDecode Crypto.Poly1305.RISCV64.Op.width limit start bytes).map (List.map liftPolySite) := by
  induction bytes generalizing start with
  | nil => by_cases h : start = limit <;> simp [decodeSequence, decodePoly, h]
  | cons chunk rest ih =>
    cases h : polyDecode chunk with
    | none => simp [decodeSequence, decodePoly, h]
    | some op =>
      by_cases width : 0 < op.width ∧ op.width = chunk.size
      · have nonempty : 0 < chunk.size := width.2 ▸ width.1
        simp [decodeSequence, decodePoly, h, guard, bind, pure, Op.width,fromPoly,Crypto.AES128CTR.RISCV64.Op.width, width, nonempty,
          ih, liftPolySite, Option.map]
        cases decodeSequence polyDecode Crypto.Poly1305.RISCV64.Op.width limit (start + chunk.size) rest <;> rfl
      · simp [decodeSequence, decodePoly, h, guard, bind, pure, Op.width,fromPoly,Crypto.AES128CTR.RISCV64.Op.width, width, failure]

private theorem poly_site (bytes : List (Array UInt8)) (off : Nat) :
    instructionAt (decodeSequence decodePoly Op.width (byteLength bytes) 0 bytes) off =
      (Crypto.Poly1305.RISCV64.decodeAt bytes off).map fromPoly := by
  unfold Crypto.Poly1305.RISCV64.decodeAt Crypto.Poly1305.RISCV64.decoded
  rw [scan_poly]
  unfold instructionAt
  cases decodeSequence polyDecode Crypto.Poly1305.RISCV64.Op.width (byteLength bytes) 0 bytes with
  | none => rfl
  | some ops =>
    change ((ops.map liftPolySite).find? (fun p => p.1 == off)).bind (some ∘ Prod.snd) =
      ((ops.find? (fun p => p.1 == off)).bind (some ∘ Prod.snd)).map fromPoly
    rw [List.find?_map]
    change ((ops.find? (fun p => p.1 == off)).map liftPolySite).bind _ =
      ((ops.find? (fun p => p.1 == off)).bind _).map _
    cases ops.find? (fun p => p.1 == off) <;> rfl

private theorem poly_fetch {base : CPU} {r : FullImage} {bytes : List (Array UInt8)} {p : Addr}
    (known : (linkedAt base).decoder r = decodePoly)
    (size : (linkedAt base).bytes r = bytes)
    (location : (linkedAt base).address r = p)
    {s : CPU} {op : PolyOp} (fetched : Crypto.Poly1305.RISCV64.fetch bytes p s = some op) :
    (linkedAt base).fetch r s = some (fromPoly op) := by
  have indexed : (linkedAt base).decode r (s.pc - (linkedAt base).address r).toNat =
      (Crypto.Poly1305.RISCV64.decodeAt bytes (s.pc - p).toNat).map fromPoly := by
    unfold Images.decode
    rw [known, size, location, poly_site]
  unfold Images.fetch
  rw [indexed, known]
  unfold Crypto.Poly1305.RISCV64.fetch at fetched
  cases expected : Crypto.Poly1305.RISCV64.decodeAt bytes (s.pc - p).toNat with
  | none =>
    rw [expected] at fetched
    contradiction
  | some opAt =>
    rw [expected] at fetched
    change (polyDecode (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) s.pc opAt.width)).map fromPoly =
      some (fromPoly op)
    exact congrArg (Option.map fromPoly) fetched

theorem embed_main {entry curr out : CPU} {events}
    (path : Replay (imagesAt entry) curr events out) :
    Replay (linkedAt entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @step before after image op remaining fetched rights rest ih =>
    cases image
    exact Replay.step (images := linkedAt entry) (r := FullImage.main) (op := op) fetched rights ih

theorem mul_image_addr {a b : CPU} (pc : a.pc = b.pc) (image : BlsG2Mul.Standard.RISCV64.FullImage) :
    (BlsG2Mul.Standard.RISCV64.linkedAt a).address image =
      (BlsG2Mul.Standard.RISCV64.linkedAt b).address image := by
  cases image
  · exact pc
  · apply BlsG2Mul.Standard.RISCV64.add_image_addr
    simp only [BlsG2Mul.Standard.RISCV64.addAnchor,pc]

theorem embed_mul {entry childStart curr out : CPU} {events}
    (start : childStart.pc = mulBase entry.pc)
    (path : Replay (BlsG2Mul.Standard.RISCV64.linkedAt childStart) curr events out) :
    Replay (linkedAt entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @step before after image op remaining fetched rights rest ih =>
    have addr := mul_image_addr (b := mulAnchor entry) start image
    refine Replay.step (images := linkedAt entry) (r := FullImage.mul image) (op := op) ?_ rights ih
    change (BlsG2Mul.Standard.RISCV64.linkedAt (mulAnchor entry)).fetch image before = some op
    unfold Images.fetch Images.decode at fetched ⊢
    rw [← addr];exact fetched

theorem embed_neg {entry curr out : CPU} {events ops}
    (path : Crypto.Poly1305.RISCV64.Replay BlsG2Neg.riscvInstructions (negBase entry.pc) curr ops events out) :
    Replay (linkedAt entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @step before after op code remaining fetched rights rest ih =>
    exact Replay.step (images := linkedAt entry) (r := FullImage.neg) (op := fromPoly op)
      (poly_fetch (base := entry) (r := FullImage.neg) rfl rfl rfl fetched) rights ih

theorem fp_image_addr {a b : CPU} (pc : a.pc = b.pc) (image : BlsFp2NegStandard.RISCV64.Image) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2NegStandard.RISCV64.Image.addr,BlsFp2NegStandard.RISCV64.calleeAddr,pc]

theorem embed_fp {entry childStart curr out : CPU} {events}
    (start : childStart.pc = BlsG2Neg.RISCV64.calleeBase (negBase entry.pc))
    (path : Crypto.BlsFp2NegStandard.RISCV64.Path childStart curr events out) :
    Replay (linkedAt entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @segment before middle final e es image segment tail ih =>
    have addr : image.addr childStart =
        (linkedAt entry).address (.fp image) := fp_image_addr (b := fpAnchor entry) start image
    have one : Replay (linkedAt entry) before e middle := by
      induction segment with
      | nil => exact .nil _
      | @step before out op remaining fetched rights rest subih =>
        exact Replay.step (images := linkedAt entry) (r := FullImage.fp image) (op := Op.core op)
          (child_fetch (base := entry) (r := FullImage.fp image) rfl rfl addr.symm fetched) rights (subih tail ih)
    exact one.append ih


#print axioms embed_mul
#print axioms embed_neg
#print axioms embed_fp
end Crypto.BlsG2MulNegX.RISCV64
