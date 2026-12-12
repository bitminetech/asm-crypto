import Proofs.BlsG1Uncompress.X86CallerReturn
import Proofs.HMACSHA256.RegionSlice

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.ARM64 (Literal imageLiteralWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem caller_read {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (p : Val) (held : callerReadAt fast base s p) :
    canonical p = true ∧ (callerAuthority fast base s rights).readable p :=
  ⟨resources.canonicalBorrow p held.protected, resources.readBorrow p held, held.protected⟩

theorem caller_write {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (p : Val) (held : (callerScope fast base s).exclusive p) :
    canonical p = true ∧ (callerAuthority fast base s rights).writable p :=
  ⟨resources.canonicalBorrow p (Or.inr held), resources.writeBorrow p held, held⟩

theorem caller_slice {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (offset len : Nat) (fits : offset + len ≤ 1368)
    (p : Val) (inside : (regionSlice (callerFrame s) offset len).Contains p) :
    (callerScope fast base s).exclusive p :=
  Or.inl (regionSlice_inside _ offset len (caller_frame_valid resources) fits _ inside)

theorem caller_read_slice {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (offset len : Nat) (fits : offset + len ≤ 1368)
    (p : Val) (inside : (regionSlice (callerFrame s) offset len).Contains p) :
    canonical p = true ∧ (callerAuthority fast base s rights).readable p :=
  caller_read resources p (.inr (.inr (.inr
    (regionSlice_inside _ offset len (caller_frame_valid resources) fits p inside))))

theorem caller_literal_read {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (kind : Literal) (p : Val)
    (held : (linkedLiteral fast base kind).Contains p) :
    canonical p = true ∧ (callerAuthority fast base s rights).readable p :=
  caller_read resources p (.inr (.inr (.inl ⟨kind, held⟩)))

theorem caller_code_readonly {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (p : Val)
    (code : (callerAuthority fast base s rights).executable p) :
    ¬(callerAuthority fast base s rights).writable p :=
  fun write => resources.separate p write.2 (Or.inr (Or.inr (Or.inl code.2)))

theorem caller_literal_disjoint {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (offset len : Nat) (fits : offset + len ≤ 1368)
    (kind : Literal) : (regionSlice (callerFrame s) offset len).Disjoint (linkedLiteral fast base kind) :=
  fun p hit => resources.separate p (caller_slice resources offset len fits p hit.1)
    (Or.inr (Or.inr (Or.inr ⟨kind, hit.2⟩)))

theorem caller_code_disjoint {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (offset len : Nat) (fits : offset + len ≤ 1368)
    (i : CompleteImage fast) : (regionSlice (callerFrame s) offset len).Disjoint (imageRegion fast base i) :=
  fun p hit => resources.separate p (caller_slice resources offset len fits p hit.1)
    (Or.inr (Or.inr (Or.inl ⟨i, hit.2⟩)))

theorem caller_literal_word {fast : Bool} {base : Val} {s t : Cpu} {rights : Authority} {events}
    (resources : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t)
    (kind : Literal) (start : Nat) (fits : start + 8 ≤ (linkedLiteral fast base kind).bytes) :
    t.mem.readSize .q ((linkedLiteral fast base kind).base + BitVec.ofNat 64 start) =
      s.mem.readSize .q ((linkedLiteral fast base kind).base + BitVec.ofNat 64 start) := by
  apply Mem.readN_congr
  intro j within
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply path.keeps_unwritable
  intro write
  have held := caller_region_contains_offset (linkedLiteral fast base kind) (resources.image.literalValid kind)
    (start + j) (by change j < 8 at within; omega)
  exact resources.separate _ write.2 (Or.inr (Or.inr (Or.inr ⟨kind, held⟩)))

theorem caller_literal_words {fast : Bool} {base : Val} {s t : Cpu} {rights : Authority} {events}
    (resources : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t)
    (kind : Literal) (fits : 48 ≤ (linkedLiteral fast base kind).bytes) :
    readWords (byteView t.mem) (linkedLiteral fast base kind).base = imageLiteralWords kind := by
  rw [← resources.image.words kind]
  have valid : (Region.mk (linkedLiteral fast base kind).base 48).Valid := by
    have original := resources.image.literalValid kind
    unfold Region.Valid at original ⊢
    dsimp only
    omega
  apply Crypto.BlsFp12Conjugate.words_agree _ _ valid
  intro p held
  have included : (linkedLiteral fast base kind).Contains p := by
    unfold Region.Contains at held ⊢
    dsimp only at held
    omega
  simp only [byteView, Arm64.Memory.ofFn]
  rw [path.keeps_unwritable p (fun write =>
    resources.separate p write.2 (Or.inr (Or.inr (Or.inr ⟨kind, included⟩))))]

end Crypto.BlsG1Uncompress.X86_64
