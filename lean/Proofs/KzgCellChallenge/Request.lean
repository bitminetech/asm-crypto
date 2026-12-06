import Proofs.KzgCellChallenge.Workspace
import Proofs.HMACSHA256.EncodedByteList
import Proofs.Borrow

namespace Crypto.Kzg.CellChallenge

open Crypto.Baseline
open EthLib.Cryptography.Kzg (Bytes48)

structure Inputs where
  commitments : Array Bytes48
  entries : Array Entry

def Inputs.work (args : Inputs) (base : Address) : Region :=
  workspace base args.commitments.size args.entries.size

def Inputs.input (args : Inputs) (base : Address) : Region :=
  Crypto.Kzg.CellChallenge.input base args.commitments.size args.entries.size

def Inputs.digest (args : Inputs) (base : Address) : Region :=
  Crypto.Kzg.CellChallenge.digest base args.commitments.size args.entries.size

def Inputs.sha (args : Inputs) : Crypto.Reference.ByteList :=
  message args.commitments args.entries

abbrev Inputs.Layout (args : Inputs) := RequestLayout args.commitments.size args.entries.size

/-- The data views read by the native wrapper. The bytes of each cell are the
canonical encoding of its 64 independent EthLib Fr values. -/
structure EncodedRequest (mem : Arm64.Memory) (args : Inputs) (layout : args.Layout) : Prop where
  header : ∀ i : Fin 7, mem.read64 (layout.base + BitVec.ofNat 64 (8 * i.val)) = layout.header[i]
  pointers : ∀ i : Fin args.commitments.size,
    mem.read64 (layout.table + BitVec.ofNat 64 (8 * i.val)) = layout.pointers[i]
  commitment : ∀ (i : Fin args.commitments.size) (j : Fin 48),
    mem.read8 (layout.pointers[i] + BitVec.ofNat 64 j.val) = args.commitments[i][j].toBitVec
  commitmentIndex : ∀ i : Fin args.entries.size,
    mem.read64 (layout.commitmentIndices + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 args.entries[i].commitmentIndex.toNat
  cellIndex : ∀ i : Fin args.entries.size,
    mem.read64 (layout.cellIndices + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 args.entries[i].cellIndex.toNat
  cell : ∀ (i : Fin args.entries.size) (j : Fin 2048),
    mem.read8 (layout.cells + BitVec.ofNat 64 (2048 * i.val + j.val)) =
      (encodeCell args.entries[i].evaluations)[j].toBitVec
  proof : ∀ (i : Fin args.entries.size) (j : Fin 48),
    mem.read8 (layout.proofs + BitVec.ofNat 64 (48 * i.val + j.val)) =
      args.entries[i].proof[j].toBitVec

def shared {args : Inputs} (layout : args.Layout) (code : List Region) : List Region :=
  layout.shared ++ code

def exclusive (args : Inputs) (result work : Address) (stack : Region) : List Region :=
  [⟨result, 32⟩, args.work work, stack]

def scope {args : Inputs} (layout : args.Layout) (code : List Region) (result work : Address)
    (stack : Region) : BorrowScope where
  shared p := ∃ r ∈ shared (args := args) layout code, r.Contains p
  exclusive p := ∃ r ∈ exclusive args result work stack, r.Contains p

structure Geometry (args : Inputs) (layout : args.Layout) (code : List Region)
    (result work : Address) (stack : Region) : Prop where
  valid : ∀ r ∈ shared (args := args) layout code ++ exclusive args result work stack, r.Valid
  aligned : ∀ r ∈ layout.shared ++ exclusive args result work stack, r.base.toNat % 8 = 0
  readWrite : ∀ a ∈ exclusive args result work stack, ∀ b ∈ shared (args := args) layout code, a.Disjoint b
  resultWork : (⟨result, 32⟩ : Region).Disjoint (args.work work)
  resultStack : (⟨result, 32⟩ : Region).Disjoint stack
  workStack : (args.work work).Disjoint stack
  shaLength : args.sha.bytes.size < 2 ^ 61

theorem Geometry.sha_slices {args : Inputs} {layout : args.Layout} {code : List Region}
    {result work : Address} {stack : Region} (g : Geometry args layout code result work stack) :
    (args.input work).Valid ∧ (args.digest work).Valid ∧ (args.input work).Disjoint (args.digest work) := by
  have valid := g.valid (args.work work) (List.mem_append_right _ (by simp [exclusive]))
  exact ⟨input_valid valid, digest_valid valid, digest_separate valid⟩

end Crypto.Kzg.CellChallenge
