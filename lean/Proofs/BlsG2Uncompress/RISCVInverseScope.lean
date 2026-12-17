import Proofs.BlsG2Uncompress.RISCVInversePath
import Proofs.ARM64.ImportedDisclosure

set_option maxRecDepth 24000
set_option maxHeartbeats 960000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (BorrowScope)
open Crypto.BlsFpInverse.RISCV64.Standard
open Crypto.ARM64.Imported (disclosure_region_offset allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Keccak256 (byteLength)

theorem code_held {sc : BorrowScope} {bytes : List (Array UInt8)}
    (rights : ScopedPermissions sc s.mem) (place : ChunkCodePlacement bytes base s.mem)
    (i : Nat) (hi : i < byteLength bytes + 2) : sc.protected (base + BitVec.ofNat 64 i) :=
  rights.exec _ ((allPerm_true_iff _ _ _ _).mp place.executable i hi)

theorem inverse_included {sc : BorrowScope} (c : Invocation base)
    (rights : ScopedPermissions sc c.cpu.mem) (p : Addr) (hit : (scope base c.cpu).protected p) :
    sc.protected p := by
  have read (h : c.cpu.mem.canRead p 1 = true) : sc.protected p := by
    have perm := (allPerm_true_iff _ _ _ _).mp ((Bool.and_eq_true _ _).mp h).1 0 (by decide)
    exact rights.read p (by simpa using perm)
  have write (h : c.cpu.mem.canWrite p 1 = true) : sc.protected p := by
    have perm := (allPerm_true_iff _ _ _ _).mp h 0 (by decide)
    exact .inr (rights.write p (by simpa using perm))
  rcases hit with (code | pow | mul | pool | one | exp | arg) | (out | stack)
  · obtain ⟨i, rfl⟩ := disclosure_region_offset _ _ code
    exact code_held rights c.inversePlacement i.val i.isLt
  · obtain ⟨i, rfl⟩ := disclosure_region_offset _ _ pow
    exact code_held rights c.powerPlacement i.val i.isLt
  · obtain ⟨i, rfl⟩ := disclosure_region_offset _ _ mul
    exact code_held rights c.productPlacement i.val i.isLt
  · exact read (c.poolRead p pool)
  · exact read (c.oneRead p one)
  · exact read (c.exponentRead p exp)
  · exact read (c.inputRead p arg)
  · exact write (c.outputWrite p out)
  · exact write (c.stackWrite p stack)

theorem InversePath.full (path : InversePath base s events t) :
    EnclosingFull (base := base) s events t := by
  cases path with
  | run c path =>
    cases path with
    | call start power _ tail =>
      have aligned : c.cpu.pc.toNat % 2 = 0 := c.pc.symm ▸ c.codeAligned
      exact ⟨_, _, _, _, _, rfl, start, (link_effect c.cpu aligned).symm ▸ power, tail⟩

#print axioms code_held
#print axioms inverse_included
#print axioms InversePath.full

end Crypto.BlsG2Uncompress.RISCV64
