import Proofs.Ed25519Expand.ARM64Equal
import Proofs.Poly1305.ARM64LinkedABI
import Proofs.ARM64.ImportedFetchTrace

namespace Crypto.Ed25519.Sign.ARM64.Expander

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.Expand.ARM64 (Invocation shaBase expandProgram)
open Crypto.SHA512Blocks.ARM64.Caller (wrapper update final)
open Crypto.SHA512Block.ARM64 (seedInitProgram blockProgram)
open Crypto.Poly1305.ARM64 (keepsPlatform)

def platformInstruction (i : Instr) : Bool := keepsPlatform i || decide (i = .nop)

def paddingOffsets : Vector Nat 7 := #v[108, 456, 460, 692, 696, 700, 1636]

def paddingProgram (base : Word) : Program := { base := base, code := [0x1f, 0x20, 0x03, 0xd5] }

/-- The seven actual alignment words inside the borrowed SHA-512 executable section. -/
def PaddingBytes (base : Word) (m : Arm64.Memory) : Prop :=
  ∀ i : Fin 7, ∀ j : Fin 4,
    m.read8 (base + BitVec.ofNat 64 (paddingOffsets[i.val] + j.val)) =
      ((paddingProgram 0#64).code[j.val]'(by exact j.isLt))

def PaddingBytes.transfer {base : Word} {m n : Arm64.Memory} (pad : PaddingBytes base m)
    (same : ∀ i : Fin 7, ∀ j : Fin 4,
      n.cells (base + BitVec.ofNat 64 (paddingOffsets[i.val] + j.val)) =
        m.cells (base + BitVec.ofNat 64 (paddingOffsets[i.val] + j.val))) :
    PaddingBytes base n :=
  fun i j => (read8_of_cell _ (same i j)).trans (pad i j)

inductive SHAPiece
  | oneShot
  | init
  | update
  | final
  | blocks
  | padding (i : Fin 7)

def SHAPiece.start : SHAPiece → Nat
  | .oneShot => 0
  | .init => 112
  | .update => 160
  | .final => 464
  | .blocks => 704
  | .padding i => paddingOffsets[i.val]

def SHAPiece.program : SHAPiece → Word → Program
  | .oneShot => wrapper
  | .init => seedInitProgram
  | .update => Crypto.SHA512Blocks.ARM64.Caller.update
  | .final => Crypto.SHA512Blocks.ARM64.Caller.final
  | .blocks => blockProgram
  | .padding _ => paddingProgram

def SHAPiece.atWord (i : Fin 410) : SHAPiece :=
  if i.val < 27 then .oneShot
  else if i.val = 27 then .padding 0
  else if i.val < 40 then .init
  else if i.val < 114 then .update
  else if i.val = 114 then .padding 1
  else if i.val = 115 then .padding 2
  else if i.val < 173 then .final
  else if i.val = 173 then .padding 3
  else if i.val = 174 then .padding 4
  else if i.val = 175 then .padding 5
  else if i.val < 409 then .blocks
  else .padding 6

def imagePlatform (p : Program) : Prop :=
  ∀ j : Fin (p.code.length / 4),
    (((p.readWordOff (4 * j.val)).bind decode).map platformInstruction).getD false = true

theorem SHAPiece.checked (item : SHAPiece) (base : Word) : imagePlatform (item.program base) := by
  cases item
  · change imagePlatform (wrapper 0#64)
    unfold imagePlatform
    decide +kernel
  · change imagePlatform (seedInitProgram 0#64)
    unfold imagePlatform
    decide +kernel
  · change imagePlatform (Crypto.SHA512Blocks.ARM64.Caller.update 0#64)
    unfold imagePlatform
    decide +kernel
  · change imagePlatform (Crypto.SHA512Blocks.ARM64.Caller.final 0#64)
    unfold imagePlatform
    decide +kernel
  · change imagePlatform (blockProgram 0#64)
    unfold imagePlatform
    decide +kernel
  · change imagePlatform (paddingProgram 0#64)
    unfold imagePlatform
    decide +kernel

theorem expandImagePlatform (profile : Crypto.Ed25519.Expand.ARM64.LinkProfile) (base : Word) :
    imagePlatform (expandProgram profile base) := by
  change imagePlatform (expandProgram profile 0#64)
  unfold imagePlatform
  cases profile <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem SHAPiece.covered : ∀ j : Fin 410,
    let p := SHAPiece.atWord j
    p.start ≤ 4 * j.val ∧ 4 * j.val + 4 ≤ p.start + (p.program 0#64).code.length := by
  decide +kernel

theorem SHAPiece.startAligned (item : SHAPiece) : item.start % 4 = 0 := by
  cases item <;> try decide
  rename_i i
  fin_cases i <;> decide

theorem SHAPiece.staticBase (item : SHAPiece) (base : Word) : (item.program base).base = base := by
  cases item <;> rfl

theorem SHAPiece.staticSize (item : SHAPiece) (base : Word) :
    (item.program base).code.length = (item.program 0#64).code.length := by
  cases item <;> rfl

theorem fetchedPlatform {a b : Program} {s : State} {i : Instr}
    (loaded : b.CodeLoaded s.mem) (checked : imagePlatform b)
    (internal : (b.externAt? s.pc).isSome = false)
    (offset : (s.pc - b.base).toNat % 4 = 0)
    (within : (s.pc - b.base).toNat + 4 ≤ b.code.length)
    (fetched : a.fetchMem s.mem s.pc = some i) : platformInstruction i = true := by
  let off := (s.pc - b.base).toNat
  have j : off / 4 < b.code.length / 4 := by omega
  have h := checked ⟨off / 4, j⟩
  have exactOff : 4 * (off / 4) = off := by omega
  change (((b.readWordOff (4 * (off / 4))).bind decode).map platformInstruction).getD false = true at h
  rw [exactOff] at h
  cases eq : (b.readWordOff off).bind decode with
  | none => simp only [eq, Option.map_none, Option.getD_none, Bool.false_eq_true] at h
  | some op =>
    have listed : b.fetch s.pc = some op := by
      unfold Program.fetch
      simpa only [internal, Bool.false_eq_true, ↓reduceIte] using eq
    have actual := loaded_fetch_of_fetch loaded listed
    have matchOp : i = op := by
      unfold Program.fetchMem at fetched actual
      split at fetched <;> try contradiction
      split at actual <;> try contradiction
      split at fetched <;> try contradiction
      split at actual <;> try contradiction
      split at fetched <;> try contradiction
      split at actual <;> try contradiction
      exact Option.some.inj (fetched.symm.trans actual)
    simpa only [eq, Option.map_some, Option.getD_some, matchOp] using h

end Crypto.Ed25519.Sign.ARM64.Expander
