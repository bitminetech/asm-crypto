import Proofs.Ed25519PublicKey.RISCV64FieldPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op Replay execute publicPath public_path PublicFlow decodeChunk checkFragment)
open Crypto.SHA512Block.RISCV64 (SegmentAccess scalar)

theorem borrowedSegment_matchedPublic_count {image : List (Array UInt8)} {code : List Op} {s t : CPU}
    {a b : BorrowScope} {known after : List Reg}
    (ps : SegmentAccess image code s (execute code s)) (pt : SegmentAccess image code t (execute code t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (checked : checkFragment image 0 code = true)
    (valid : (image.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n)
    (flow : publicPath code known = some after) (same : PublicFlow known s t) :
    ∃ es, BorrowedSailTrace a.protected s es (execute code s) ∧
      BorrowedSailTrace b.protected t es (execute code t) ∧ PublicFlow after (execute code s) (execute code t) ∧ es.length = code.length := by
  obtain ⟨events, out⟩ := public_path flow same
  have observed := (observePoly_eq code s).trans (events.trans (observePoly_eq code t).symm)
  exact ⟨_, borrowedSegment_observed ps checked valid decode rs,
    observed.symm ▸ borrowedSegment_observed pt checked valid decode rt, out, observePolyCode_length _ _⟩

private theorem borrowedReplay_observed {image : List (Array UInt8)} {code : List Op} {s out : CPU}
    {scope : BorrowScope} {events}
    (place : SegmentAccess image code s out) (path : Replay image s.pc s code events out)
    (rights : ScopedPermissions scope s.mem)
    (valid : (image.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n) :
    BorrowedSailTrace scope.protected s (observePolyCode code s) out := by
  have held (j : Nat) (bound : j < Crypto.Keccak256.byteLength image + 2) :
      scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp place.placement.executable j bound)
  rw [← observedPolyReplay path]
  exact BorrowedSailTrace.fromPolyReplay path place.imageBytes place.executable place.placement held rights
    (place.dataRAM events path) valid decode

theorem borrowedReplay_matchedPublic_count {image : List (Array UInt8)} {code : List Op} {s t u v : CPU}
    {a b : BorrowScope} {known after : List Reg} {first second}
    (ps : SegmentAccess image code s u) (pt : SegmentAccess image code t v)
    (pathS : Replay image s.pc s code first u) (pathT : Replay image t.pc t code second v)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (valid : (image.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n)
    (flow : publicPath code known = some after) (same : PublicFlow known s t) :
    ∃ es, BorrowedSailTrace a.protected s es u ∧ BorrowedSailTrace b.protected t es v ∧
      PublicFlow after u v ∧ es.length = code.length := by
  obtain ⟨events, publicAfter⟩ := public_path flow same
  have observed := (observePoly_eq code s).trans (events.trans (observePoly_eq code t).symm)
  have outcome {image : List (Array UInt8)} {base s out code events}
      (path : Replay image base s code events out) : execute code s = out := by
    induction path with
    | nil => rfl
    | step _ _ _ ih => exact ih
  rw [outcome pathS, outcome pathT] at publicAfter
  exact ⟨_, borrowedReplay_observed ps pathS rs valid decode,
    observed.symm ▸ borrowedReplay_observed pt pathT rt valid decode, publicAfter, observePolyCode_length _ _⟩

theorem borrowedReplay_matchedPublic {image : List (Array UInt8)} {code : List Op} {s t u v : CPU}
    {a b : BorrowScope} {known after : List Reg} {first second}
    (ps : SegmentAccess image code s u) (pt : SegmentAccess image code t v)
    (pathS : Replay image s.pc s code first u) (pathT : Replay image t.pc t code second v)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (valid : (image.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n)
    (flow : publicPath code known = some after) (same : PublicFlow known s t) :
    ∃ es, BorrowedSailTrace a.protected s es u ∧ BorrowedSailTrace b.protected t es v ∧
      PublicFlow after u v := by
  obtain ⟨es, first, second, equal, _⟩ := borrowedReplay_matchedPublic_count
    ps pt pathS pathT rs rt valid decode flow same
  exact ⟨es, first, second, equal⟩

theorem observeAppend (a b : List Op) (s : CPU) :
    observePolyCode (a ++ b) s = observePolyCode a s ++ observePolyCode b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observePolyCode, ih, execute, Crypto.Poly1305.RISCV64.execute, List.foldl_cons]

theorem scalarReturn_observedPublic {code : List Op} {s t : CPU}
    (same : PublicFlow [0, 2] s t) (defined : (publicPath code [0, 2]).isSome = true) :
    observePolyCode (code ++ [scalar .ret 2]) s = observePolyCode (code ++ [scalar .ret 2]) t := by
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp defined
  obtain ⟨events, exit⟩ := public_path checked same
  have common := (observePoly_eq code s).trans (events.trans (observePoly_eq code t).symm)
  have tail (u : CPU) : observePolyCode [scalar .ret 2] u = [[Access.fetch u.pc 2]] := rfl
  rw [observeAppend, observeAppend, common, tail, tail, exit.pc]

set_option maxRecDepth 8192 in
theorem borrowedSegment_matchedPublic {image : List (Array UInt8)} {code : List Op} {s t : CPU}
    {a b : BorrowScope} {known after : List Reg}
    (ps : SegmentAccess image code s (execute code s)) (pt : SegmentAccess image code t (execute code t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (checked : checkFragment image 0 code = true)
    (valid : (image.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n)
    (flow : publicPath code known = some after) (same : PublicFlow known s t) :
    ∃ es, BorrowedSailTrace a.protected s es (execute code s) ∧
      BorrowedSailTrace b.protected t es (execute code t) ∧ PublicFlow after (execute code s) (execute code t) := by
  obtain ⟨es, a', b', agree, _⟩ := borrowedSegment_matchedPublic_count ps pt rs rt checked valid decode flow same
  exact ⟨es, a', b', agree⟩

end Crypto.Ed25519.PublicKey.RISCV64
