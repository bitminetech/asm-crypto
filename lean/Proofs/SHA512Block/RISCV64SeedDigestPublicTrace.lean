import Proofs.SHA512Block.RISCV64SeedDigestSail
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count)

private def wordInputs : List Reg := [0, 2, 5, 8, 9]
private def byteInputs : List Reg := [0, 2, 5, 8, 9, 28, 29]
private def afterLoad := (publicPath digestLoad wordInputs).getD []
private def afterByte := (publicPath digestByte byteInputs).getD []
private def afterAdvance := (publicPath digestAdvance byteInputs).getD []

set_option maxRecDepth 8192 in
private theorem digestBytes_count {s t : CPU} {a b : BorrowScope}
    (ps : DigestWordPlacement s) (pt : DigestWordPlacement t)
    (rs : ScopedPermissions a (execute digestLoad s).mem) (rt : ScopedPermissions b (execute digestLoad t).mem)
    (same : PublicFlow byteInputs (execute digestLoad s) (execute digestLoad t)) (n : Nat) (bound : n ≤ 8) :
    ∃ es, BorrowedSailTrace a.protected (execute digestLoad s) es (digestWordRun (execute digestLoad s) n) ∧
      BorrowedSailTrace b.protected (execute digestLoad t) es (digestWordRun (execute digestLoad t) n) ∧
      PublicFlow byteInputs (digestWordRun (execute digestLoad s) n) (digestWordRun (execute digestLoad t) n) ∧ es.length ≤ n * 32 := by
  have flow : publicPath digestByte byteInputs = some afterByte := by decide +kernel
  have subset : ∀ r : Reg, r ∈ byteInputs → r ∈ afterByte := by decide +kernel
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ n ih =>
    obtain ⟨_, moreS, moreT, ready, prev⟩ := ih (by omega)
    obtain ⟨_, nextS, nextT, advanced, c0⟩ := borrowedSegment_matchedPublic_count (ps.byte ⟨n, by omega⟩) (pt.byte ⟨n, by omega⟩)
      (rs.preserved moreS.permissions) (rt.preserved moreT.permissions)
      (by decide +kernel) (by decide +kernel) digestByte_decode flow ready
    refine ⟨_, moreS.append nextS, moreT.append nextT, ⟨advanced.pc, fun r h => advanced.regs r (subset r h)⟩, ?_⟩
    simp only [List.length_append, c0]
    have step : digestByte.length ≤ 32 := by decide +kernel
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem digestWordTrace_count {s t : CPU} {a b : BorrowScope}
    (ps : DigestWordPlacement s) (pt : DigestWordPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow wordInputs s t) :
    ∃ es, BorrowedSailTrace a.protected s es (emitDigestWord s) ∧
      BorrowedSailTrace b.protected t es (emitDigestWord t) ∧ PublicFlow wordInputs (emitDigestWord s) (emitDigestWord t) ∧ es.length ≤ 320 := by
  have loadFlow : publicPath digestLoad wordInputs = some afterLoad := by decide +kernel
  have advanceFlow : publicPath digestAdvance byteInputs = some afterAdvance := by decide +kernel
  have loadSubset : ∀ r : Reg, r ∈ byteInputs → r ∈ afterLoad := by decide +kernel
  have advanceSubset : ∀ r : Reg, r ∈ wordInputs → r ∈ afterAdvance := by decide +kernel
  obtain ⟨_, loadS, loadT, loaded, c0⟩ := borrowedSegment_matchedPublic_count ps.load pt.load rs rt
    (by decide +kernel) (by decide +kernel) digestLoad_decode loadFlow same
  obtain ⟨_, bytesS, bytesT, emitted, c1⟩ := digestBytes_count ps pt (rs.preserved loadS.permissions) (rt.preserved loadT.permissions)
    ⟨loaded.pc, fun r h => loaded.regs r (loadSubset r h)⟩ 8 (by decide)
  have interS := loadS.append bytesS
  have interT := loadT.append bytesT
  obtain ⟨_, tailS, tailT, ended, c2⟩ := borrowedSegment_matchedPublic_count ps.advance pt.advance
    (rs.preserved interS.permissions) (rt.preserved interT.permissions)
    (by decide +kernel) (by decide +kernel) digestAdvance_decode advanceFlow emitted
  refine ⟨_, interS.append tailS, interT.append tailT, ⟨ended.pc, fun r h => ended.regs r (advanceSubset r h)⟩, ?_⟩
  simp only [List.length_append, c0, c2]
  have short : digestLoad.length + digestAdvance.length ≤ 64 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem emitDigest_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : DigestPlacement s) (pt : DigestPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 5, 8, 9] s t) (n : Nat) (bound : n ≤ 8) :
    ∃ es, BorrowedSailTrace a.protected s es (emitDigest s n) ∧
      BorrowedSailTrace b.protected t es (emitDigest t n) ∧ PublicFlow [0, 2, 5, 8, 9] (emitDigest s n) (emitDigest t n) ∧ es.length ≤ n * 320 := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ n ih =>
    obtain ⟨_, prevS, prevT, ready, prev⟩ := ih (by omega)
    obtain ⟨_, nextS, nextT, after, step⟩ := digestWordTrace_count (ps.word ⟨n, by omega⟩) (pt.word ⟨n, by omega⟩)
      (rs.preserved prevS.permissions) (rt.preserved prevT.permissions) ready
    refine ⟨_, prevS.append nextS, prevT.append nextT, after, ?_⟩
    simp only [List.length_append]
    omega

set_option maxRecDepth 8192 in
theorem emitDigest_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : DigestPlacement s) (pt : DigestPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 5, 8, 9] s t) (n : Nat) (bound : n ≤ 8) :
    ∃ es, BorrowedSailTrace a.protected s es (emitDigest s n) ∧
      BorrowedSailTrace b.protected t es (emitDigest t n) ∧ PublicFlow [0, 2, 5, 8, 9] (emitDigest s n) (emitDigest t n) := by
  obtain ⟨es, a, b, f, _⟩ := emitDigest_sailTracePublic_count ps pt rs rt same n bound
  exact ⟨es, a, b, f⟩

end Crypto.SHA512Block.RISCV64
