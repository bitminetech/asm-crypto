import Proofs.Ed25519Hash.RISCV64PrefixReplay
import Proofs.SHA512Block.RISCV64SeedInitAdmission
import Proofs.SHA512Block.RISCV64SeedInitPublicTrace
import Proofs.Ed25519PublicKey.RISCV64BorrowedSHA

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (CPU Access)
open Crypto.SHA512Block.RISCV64 (SeedInitAdmission SeedInitInput SeedInitResult
  seedInit_fromCaller seedInitCall_result seedInit_image seedInit_decode seedInitCall_sailTracePublic)
open Crypto.SHA512.RISCV64 (buffer pool rvRun)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_observed observePolyCode)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def initWrites (s : CPU) : Region := ⟨buffer s, 72⟩
def initIV (s : CPU) : Region := ⟨pool s, 64⟩

structure InitMemory (s : CPU) : Prop where
  admission : SeedInitAdmission s
  stateValid : (initWrites s).Valid
  ivValid : (initIV s).Valid
  disjoint : (initWrites s).Disjoint (initIV s)
  ivBytes : ∀ j : Fin 64, s.mem.read8 (pool s + BitVec.ofNat 64 j.val) =
    Crypto.SHA512.RISCV64IV[j.val]!.toBitVec
  returnEven : (s.reg 1#5).toNat % 2 = 0

theorem InitMemory.input {s : CPU} (m : InitMemory s) : SeedInitInput s := by
  refine ⟨⟨?_⟩, m.ivBytes, m.returnEven⟩
  intro i hi j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside := caller_region_contains_offset _ m.ivValid (8 * i + j.val)
    (by have := j.isLt; change 8 * i + j.val < 64; omega)
  exact caller_outside_delta _ m.stateValid _ (fun h => m.disjoint _ ⟨h, inside⟩)

theorem init_replayed {s : CPU} {scope : BorrowScope}
    (g : InitMemory s) (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode Crypto.SHA512.rvOps s) (rvRun s) ∧
      SeedInitResult s (rvRun s) := by
  have place := seedInit_fromCaller s g.admission
  rw [seedInit_image] at place
  exact ⟨borrowedSegment_observed place (by decide +kernel) (by decide +kernel) seedInit_decode rights,
    seedInitCall_result s g.input⟩

theorem init_matched {s t : CPU} {a b : BorrowScope}
    (gs : InitMemory s) (gt : InitMemory t) (rs : ScopedPermissions a s.mem)
    (rt : ScopedPermissions b t.mem) (same : PublicFlow [0, 1, 10] s t) :
    ∃ events, BorrowedSailTrace a.protected s events (rvRun s) ∧
      BorrowedSailTrace b.protected t events (rvRun t) ∧
      SeedInitResult s (rvRun s) ∧ SeedInitResult t (rvRun t) := by
  obtain ⟨events, pathS, pathT⟩ := seedInitCall_sailTracePublic
    (seedInit_fromCaller s gs.admission) (seedInit_fromCaller t gt.admission) rs rt same
  exact ⟨events, pathS, pathT, seedInitCall_result s gs.input, seedInitCall_result t gt.input⟩

end Crypto.Ed25519.Hash.RISCV64
