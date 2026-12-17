import Proofs.BlsG1Mul.RISCVStandardLinked
import Proofs.KzgG1Lincomb.RISCVRoutes

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength fetchBytes)

def embedScalar (op : Crypto.Poly1305.RISCV64.Op) : Op := .core (.core op)
private def readCode (m : Crypto.RISCV64.Memory) (p : Addr) : UInt8 := UInt8.ofBitVec (m.read8 p)

inductive Piece where
  | parent
  | scalar
  | field
  | group (r : Crypto.BlsG1Add.Standard.RISCV64.Image)

def groupEntry (s : CPU) : CPU := { s with pc := receiver s.pc .sum }

def images (s : CPU) : Images Piece where
  bytes
    | .parent => Image.riscvInstructions
    | .scalar => Crypto.Kzg.FrCanonical.riscvInstructions
    | .field => Crypto.Kzg.FrMul.riscvInstructions
    | .group r => r.bytes
  address
    | .parent => s.pc
    | .scalar => receiver s.pc .canonical
    | .field => Crypto.Kzg.FrCanonical.RISCV64.multiplyBase (receiver s.pc .canonical)
    | .group r => r.addr (groupEntry s)
  decoder
    | .parent => Crypto.P256.PointMul.RISCV64.decodeChunk
    | .group _ => Crypto.BlsG1Mul.Standard.RISCV64.decodeChild
    | _ => fun b => (Crypto.Poly1305.RISCV64.decodeChunk b).map embedScalar

variable {base s t : CPU} {events : List (List Access)}

private theorem map_scan {A : Type} (decodeA : Array UInt8 → Option A) (width : A → Nat) (lift : A → Op)
    (widthEq : ∀ op, (lift op).width = width op) (limit offset : Nat) (bytes : List (Array UInt8)) :
    decodeSequence (fun bytes => (decodeA bytes).map lift) Op.width limit offset bytes =
      (decodeSequence decodeA width limit offset bytes).map (List.map (fun item => (item.1, lift item.2))) := by
  induction bytes generalizing offset with
  | nil => by_cases h : offset = limit <;> simp [decodeSequence, h]
  | cons bytes rest ih =>
    cases parsed : decodeA bytes with
    | none => simp [decodeSequence, parsed, Bind.bind, Option.bind]
    | some op =>
      simp only [decodeSequence, parsed, Option.map_some]
      change (_root_.guard (0 < (lift op).width ∧ (lift op).width = bytes.size) : Option Unit).bind _ =
        _
      rw [widthEq]
      change Option.bind _ _ = (Option.bind (_root_.guard (0 < width op ∧ width op = bytes.size)) _).map _
      cases checked : (_root_.guard (0 < width op ∧ width op = bytes.size) : Option Unit) with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        rw [ih]
        cases decodeSequence decodeA width limit (offset + width op) rest <;> rfl

private theorem map_offset {A : Type} (decodeA : Array UInt8 → Option A) (width : A → Nat) (lift : A → Op)
    (widthEq : ∀ a, (lift a).width = width a) (limit off : Nat) (bytes : List (Array UInt8)) :
    instructionAt (decodeSequence (fun bytes => (decodeA bytes).map lift) Op.width limit 0 bytes) off =
      (instructionAt (decodeSequence decodeA width limit 0 bytes) off).map lift := by
  rw [map_scan decodeA width lift widthEq]
  cases h : decodeSequence decodeA width limit 0 bytes with
  | none => rfl
  | some items =>
    change ((items.map (fun item => (item.1, lift item.2))).find? (fun item => item.1 == off)).bind
      (fun item => some item.2) = ((items.find? (fun item => item.1 == off)).bind
      (fun item => some item.2)).map lift
    rw [List.find?_map]
    change ((items.find? (fun item => item.1 == off)).map (fun item => (item.1, lift item.2))).bind _ = _
    cases items.find? (fun item => item.1 == off) <;> rfl

theorem embed_scalar {r : Piece} {ops : List Crypto.Poly1305.RISCV64.Op}
    (dec : (images base).decoder r = fun b => (Crypto.Poly1305.RISCV64.decodeChunk b).map embedScalar)
    (path : Crypto.Poly1305.RISCV64.Replay ((images base).bytes r) ((images base).address r) s ops events t) :
    Replay (images base) s events t := by
  induction path with
  | nil => exact .nil _
  | @step s t op ops events fetched grants tail ih =>
    have decoded (off : Nat) : (images base).decode r off =
        (Crypto.Poly1305.RISCV64.decodeAt ((images base).bytes r) off).map embedScalar := by
      unfold Images.decode Crypto.Poly1305.RISCV64.decodeAt Crypto.Poly1305.RISCV64.decoded
      rw [dec]
      apply map_offset
      intro
      rfl
    have fetch : (images base).fetch r s = some (embedScalar op) := by
      unfold Images.fetch
      rw [decoded,dec]
      unfold Crypto.Poly1305.RISCV64.fetch at fetched
      cases h : Crypto.Poly1305.RISCV64.decodeAt ((images base).bytes r)
          (s.pc - (images base).address r).toNat with
      | none => simp only [h,Bind.bind,Option.bind_none] at fetched; contradiction
      | some q =>
        simp only [h,Option.map_some,Option.bind_some,Bind.bind] at fetched ⊢
        change (Crypto.Poly1305.RISCV64.decodeChunk (fetchBytes (readCode s.mem) s.pc q.width)).map embedScalar = _
        change Crypto.Poly1305.RISCV64.decodeChunk (fetchBytes (readCode s.mem) s.pc q.width) = some op at fetched
        rw [fetched]
        rfl
    exact .step fetch grants ih


theorem embed_parent (p : Replay (imagesAt base.pc) s events t) : Replay (images base) s events t := by
  induction p with
  | nil => exact .nil _
  | @step s t r op _ f g _ ih => exact Replay.step (images := images base) (r := Piece.parent) (op := op) f g ih

open Crypto.BlsG1Mul.Standard.RISCV64 (decodeChild ChildOp childDecode)

private theorem child_fetch {base : CPU} {r : Piece} {bytes : List (Array UInt8)} {p : Addr}
    (known : (images base).decoder r = decodeChild)
    (size : (images base).bytes r = bytes)
    (location : (images base).address r = p)
    {s : CPU} {op : ChildOp} (fetched : Crypto.P256.ModAdd.RISCV64.Linked.fetch bytes p s = some op) :
    (images base).fetch r s = some (.core op) := by
  have indexed : (images base).decode r (s.pc - (images base).address r).toNat =
      (Crypto.P256.ModAdd.RISCV64.Linked.decodeAt bytes (s.pc - p).toNat).map Op.core := by
    unfold Images.decode
    rw [known, size, location]
    exact map_offset childDecode Crypto.AES128CTR.RISCV64.Op.width Op.core (fun _ => rfl) _ _ bytes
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

theorem embed_add {entry childStart curr out : CPU} {events}
    (start : childStart.pc = receiver entry.pc .sum)
    (path : Crypto.BlsG1Add.Standard.RISCV64.Path childStart curr events out) :
    Replay (images entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @segment before middle final e es image segment tail ih =>
    have addr : image.addr childStart =
        (images entry).address (.group image) := by cases image <;> simp [images,groupEntry, Crypto.BlsG1Add.Standard.RISCV64.Image.addr, start]
    have one : Replay (images entry) before e middle := by
      induction segment with
      | nil => exact .nil _
      | @step before out op remaining fetched rights rest subih =>
        exact Replay.step (images := images entry) (r := Piece.group image) (op := Op.core op)
          (child_fetch (base := entry) (r := Piece.group image) rfl rfl addr.symm fetched) rights (subih tail ih)
    exact one.append ih


theorem Walk.linked (p : Walk base.pc s events t) : Replay (images base) s events t := by
  induction p with
  | main p => exact embed_parent p
  | scalar p => exact embed_scalar (r := .scalar) rfl p
  | field p => exact embed_scalar (r := .field) rfl p
  | add pc p => exact embed_add pc p
  | append _ _ x y => exact x.append y

#print axioms Walk.linked
end Crypto.Kzg.G1Lincomb.RISCV64
