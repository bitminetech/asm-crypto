import Proofs.KzgFft.RISCVFragments
import Proofs.KzgFft.RISCVReverse
import Proofs.KzgFrAdd.RISCVPath
import Proofs.KzgFrSub.RISCVPath
import Models.KzgFrMulImage

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op observations runCode DataGrants embedScalar readCode)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength fetchBytes)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

def reversalBase (base : Addr) := base + BitVec.ofInt 64 Image.riscvReversalDelta

def receiver (base : Addr) (op : Field) := base + BitVec.ofInt 64
  (match op with
   | .sub => Image.riscvSubDelta
   | .add | .double => Image.riscvAddDelta
   | .mul | .scale => Image.riscvMulDelta)

inductive Piece where
  | main
  | reversal
  | mul
  | add
  | sub

def liftCore (i : Crypto.AES128CTR.RISCV64.Op) : Op := .core (.core i)

def images (base : Addr) : Images Piece where
  bytes
    | .main => Image.riscvInstructions
    | .reversal => Crypto.KzgBitReversal.riscvInstructions
    | .mul => FrMul.riscvInstructions
    | .add => FrAdd.riscvInstructions
    | .sub => FrSub.riscvInstructions
  address
    | .main => base
    | .reversal => reversalBase base
    | .mul => receiver base .mul
    | .add => receiver base .add
    | .sub => receiver base .sub
  decoder
    | .main => decodeChunk
    | .mul | .reversal => fun b => (Crypto.Poly1305.RISCV64.decodeChunk b).map embedScalar
    | .add | .sub => fun b => (Crypto.AES128CTR.RISCV64.decodeChunk b).map liftCore

variable {base : Addr} {s t : CPU} {events : List (List Access)}

theorem main_checked {off : Nat} {ops : List Op} (base : Addr)
    (checked : checkFragment referenceImages () off ops = true) :
    checkFragment (images base) .main off ops = true := by
  induction ops generalizing off with
  | nil => rfl
  | cons i rest ih =>
    simp only [checkFragment,Bool.and_eq_true] at checked ⊢
    exact ⟨checked.1,ih checked.2⟩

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

abbrev Core := Crypto.AES128CTR.RISCV64.Op

theorem extend (ops : List Core) (s : CPU)
    (grants : Crypto.AES128CTR.RISCV64.DataGrants ops s) :
    DataGrants (ops.map liftCore) s ∧
      runCode (ops.map liftCore) s = Crypto.P256.ModAdd.RISCV64.execute ops s ∧
      observations (ops.map liftCore) s = Crypto.AES128CTR.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons op tail ih =>
    obtain ⟨g,e,h⟩ := ih (op.step s) grants.2
    exact ⟨⟨grants.1,g⟩,e,congrArg (List.cons (op.accesses s)) h⟩

theorem embed_core {r : Piece} {ops : List Core}
    (checked : checkFragment (images base) r 0 (ops.map liftCore) = true)
    (code : Loaded (images base) s.mem) (pc : s.pc = (images base).address r)
    (exec : CodeGrants ((images base).bytes r) ((images base).address r) s)
    (grants : Crypto.AES128CTR.RISCV64.DataGrants ops s) :
    Replay (images base) s (Crypto.AES128CTR.RISCV64.observations ops s)
      (Crypto.P256.ModAdd.RISCV64.execute ops s) := by
  obtain ⟨g,e,h⟩ := extend ops s grants
  rw [← e,← h]
  exact fragment_replay checked (by simpa using pc) code exec g

theorem add_checked (base : Addr) :
    checkFragment (images base) .add 0 (FrAdd.RISCV64.code.map liftCore) = true := by
  change checkFragment (images 0) .add 0 (FrAdd.RISCV64.code.map liftCore) = true
  decide +kernel

theorem sub_checked (base : Addr) :
    checkFragment (images base) .sub 0 (FrSub.RISCV64.code.map liftCore) = true := by
  change checkFragment (images 0) .sub 0 (FrSub.RISCV64.code.map liftCore) = true
  decide +kernel

end Crypto.Kzg.Fft.RISCV64
