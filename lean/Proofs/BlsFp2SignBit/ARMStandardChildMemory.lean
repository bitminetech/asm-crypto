import Proofs.BlsFp2SignBit.ARMStandardChildScope

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

variable {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}

private theorem ChildPoint.code_loaded (g : ChildPoint parent upper actual)
    (image : Arm64.Program) (r : Region) (location : image.base = r.base) (size : image.code.length = r.bytes)
    (valid : r.Valid) (included : ∀ p, r.Contains p → (childScope base actual).protected p)
    (loaded : image.CodeLoaded actual.mem) : image.CodeLoaded g.view.mem := by
  apply codeLoaded_of_cells loaded
  intro i fits
  apply g.borrow_agrees
  apply included
  rw [location]
  exact caller_region_contains_offset _ valid i (size ▸ fits)

private theorem fold_byte_count (chunks : List (Array UInt8)) (acc : Array UInt8) :
    (chunks.foldl (· ++ ·) acc).size = chunks.foldl (fun n chunk => n + chunk.size) acc.size := by
  induction chunks generalizing acc with
  | nil => rfl
  | cons chunk tail ih =>
    simp only [List.foldl_cons, ih, Array.size_append]

private theorem routine_size (base : Word) (chunks : List (Array UInt8)) :
    (Crypto.Poly1305.ARM64.routineImage chunks base).code.length =
      chunks.foldl (fun n chunk => n + chunk.size) 0 := by
  simp [Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, fold_byte_count]

private theorem sign_size (base : Word) : (signImage base).code.length = (signCode base).bytes := by
  exact (routine_size (signBase base) Crypto.BlsFpSignBit.Standard.arm64Instructions).trans
    (show Crypto.BlsFpSignBit.Standard.arm64Instructions.foldl (fun n chunk => n + chunk.size) 0 = 164 by decide +kernel)

private theorem canonical_size (base : Word) : (canonicalImage base).code.length = (canonicalCode base).bytes := by
  exact (routine_size (Crypto.BlsFpSignBit.ARM64.StandardCall.canonicalBase (signBase base))
      Crypto.BlsFpCanonical.Standard.arm64Instructions).trans
    (show Crypto.BlsFpCanonical.Standard.arm64Instructions.foldl (fun n chunk => n + chunk.size) 0 = 92 by decide +kernel)

private theorem multiply_size (base : Word) : (multiplyImage base).code.length = (multiplyCode base).bytes := by
  exact (routine_size (Crypto.BlsFpCanonical.ARM64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.ARM64.StandardCall.canonicalBase (signBase base)))
      Crypto.BlsFpMul.Standard.arm64Instructions).trans
    (show Crypto.BlsFpMul.Standard.arm64Instructions.foldl (fun n chunk => n + chunk.size) 0 = 1824 by decide +kernel)

theorem ChildPoint.sign_code_loaded (g : ChildPoint parent upper actual) : (signImage base).CodeLoaded g.view.mem :=
  g.code_loaded (signImage base) (signCode base) rfl (sign_size base) parent.signValid
    (fun _ h => .inl (.inl h)) g.signLoaded

theorem ChildPoint.canonical_code_loaded (g : ChildPoint parent upper actual) :
    (canonicalImage base).CodeLoaded g.view.mem :=
  g.code_loaded (canonicalImage base) (canonicalCode base) rfl (canonical_size base) parent.canonicalValid
    (fun _ h => .inl (.inr (.inl h))) g.canonicalLoaded

theorem ChildPoint.multiply_code_loaded (g : ChildPoint parent upper actual) :
    (multiplyImage base).CodeLoaded g.view.mem :=
  g.code_loaded (multiplyImage base) (multiplyCode base) rfl (multiply_size base) parent.multiplyValid
    (fun _ h => .inl (.inr (.inr (.inl h)))) g.multiplyLoaded

theorem ChildPoint.read_byte (g : ChildPoint parent upper actual) (p : Word)
    (inside : (childScope base actual).protected p) (read : actual.mem.canRead p 1 = true) :
    g.view.mem.canRead p 1 = true := by
  have same : CellsOnRange g.view.mem actual.mem p 1 := by
    intro i h
    have zero : i = 0 := by omega
    subst i
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using g.borrow_agrees p inside
  rw [canRead_cells_eq _ _ _ _ same]
  exact read

theorem ChildPoint.write_byte (g : ChildPoint parent upper actual) (p : Word)
    (inside : (childScope base actual).exclusive p) (write : actual.mem.canWrite p 1 = true) :
    g.view.mem.canWrite p 1 = true := by
  have same : CellsOnRange g.view.mem actual.mem p 1 := by
    intro i h
    have zero : i = 0 := by omega
    subst i
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using g.borrow_agrees p (.inr inside)
  rw [canWrite_cells_eq _ _ _ _ same]
  exact write

theorem ChildPoint.read_word (g : ChildPoint parent upper actual) (r : Region) (valid : r.Valid)
    (included : ∀ p, r.Contains p → (childScope base actual).protected p) (offset : Nat) (fits : offset + 8 ≤ r.bytes) :
    g.view.mem.read64 (r.base + BitVec.ofNat 64 offset) = actual.mem.read64 (r.base + BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro i
  apply g.borrow_agrees
  apply included
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have bound := i.isLt; omega)

theorem ChildPoint.read_words (g : ChildPoint parent upper actual) (r : Region) (valid : r.Valid)
    (included : ∀ p, r.Contains p → (childScope base actual).protected p) (fits : 48 ≤ r.bytes) :
    readWords g.view.mem r.base = readWords actual.mem r.base := by
  have first := g.read_word r valid included 0 (by omega)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  have at8 : g.view.mem.read64 (r.base + (8 : Word)) = actual.mem.read64 (r.base + (8 : Word)) :=
    g.read_word r valid included 8 (by omega)
  have at16 : g.view.mem.read64 (r.base + (16 : Word)) = actual.mem.read64 (r.base + (16 : Word)) :=
    g.read_word r valid included 16 (by omega)
  have at24 : g.view.mem.read64 (r.base + (24 : Word)) = actual.mem.read64 (r.base + (24 : Word)) :=
    g.read_word r valid included 24 (by omega)
  have at32 : g.view.mem.read64 (r.base + (32 : Word)) = actual.mem.read64 (r.base + (32 : Word)) :=
    g.read_word r valid included 32 (by omega)
  have at40 : g.view.mem.read64 (r.base + (40 : Word)) = actual.mem.read64 (r.base + (40 : Word)) :=
    g.read_word r valid included 40 (by omega)
  unfold readWords
  rw [first, at8, at16, at24, at32, at40]

end Crypto.BlsFp2SignBit.ARM64.StandardCall
