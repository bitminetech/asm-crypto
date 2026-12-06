import Proofs.SHA512Block.RISCV64BorrowedPoly
import Models.RISCV64SailDecodeAES

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure BorrowedBranch (P : Addr → Prop) (s : CPU) (r : Reg) (disp : Addr) : Prop where
  code : ∀ j < 4, P (s.pc + BitVec.ofNat 64 j)
  fetch : FetchPlacement s.mem s.pc
  decoded : ∀ m : Machine, DecodeProfile m → ∃ ast,
    decodeFetched m (instructionBits s.mem s.pc) = some (4, .ok ast m) ∧
    aesInstruction (4, ast) = some (.branchNonnegative r disp)
  even : disp.toNat % 2 = 0

inductive SeedBorrowedTrace (P : Addr → Prop) : CPU → List (List Access) → CPU → Prop where
  | poly {s out events} : BorrowedPolyTrace P s events out → SeedBorrowedTrace P s events out
  | branch {s r disp} : BorrowedBranch P s r disp → SeedBorrowedTrace P s [[.fetch s.pc 4]]
    ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative r disp).step s)
  | append {s t out a b} : SeedBorrowedTrace P s a t → SeedBorrowedTrace P t b out →
    SeedBorrowedTrace P s (a ++ b) out

theorem SeedBorrowedTrace.permissions {P : Addr → Prop} {s out events} (path : SeedBorrowedTrace P s events out) (p : Addr) :
    out.mem.perm p = s.mem.perm p := by
  induction path with
  | poly steps => exact steps.permissions p
  | branch => simp only [Crypto.AES128CTR.RISCV64.Op.step]; split <;> rfl
  | append _ _ a b => exact b.trans a

def ScopedSeedPhase (scope : BorrowScope) (s out : CPU) : Prop :=
  ScopedPermissions scope s.mem → ∃ events, SeedBorrowedTrace scope.protected s events out

theorem ScopedSeedPhase.refl (scope : BorrowScope) (s : CPU) : ScopedSeedPhase scope s s :=
  fun _ => ⟨[], .poly (.nil _)⟩

theorem ScopedSeedPhase.trans {scope s t out}
    (front : ScopedSeedPhase scope s t) (back : ScopedSeedPhase scope t out) :
    ScopedSeedPhase scope s out := by
  intro rights
  obtain ⟨a, first⟩ := front rights
  obtain ⟨b, last⟩ := back (rights.preserved first.permissions)
  exact ⟨a ++ b, first.append last⟩

theorem ScopedSeedPhase.loop {scope : BorrowScope} (n : Nat) (states : Nat → CPU)
    (steps : ∀ i : Fin n, ScopedSeedPhase scope (states i.val) (states (i.val + 1))) :
    ScopedSeedPhase scope (states 0) (states n) := by
  induction n with
  | zero => exact .refl scope _
  | succ n ih => exact (ih (fun i => steps ⟨i.val, by omega⟩)).trans (steps ⟨n, by omega⟩)

theorem ScopedSeedPhase.segment {bytes : List (Array UInt8)} {code : List Op} {s : CPU}
    {scope : BorrowScope} (place : SegmentAccess bytes code s (execute code s))
    (checked : checkFragment bytes 0 code = true)
    (valid : (bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n) :
    ScopedSeedPhase scope s (execute code s) := by
  intro rights
  obtain ⟨events, path⟩ := ScopedPolyPhase.segment place checked valid decode rights
  exact ⟨events, .poly path⟩

theorem ScopedSeedPhase.branch {scope : BorrowScope} {s : CPU} {r : Reg} {disp : Addr}
    (fetch : FetchPlacement s.mem s.pc)
    (decoded : ∀ m : Machine, DecodeProfile m → ∃ ast,
      decodeFetched m (instructionBits s.mem s.pc) = some (4, .ok ast m) ∧
      aesInstruction (4, ast) = some (.branchNonnegative r disp))
    (even : disp.toNat % 2 = 0) :
    ScopedSeedPhase scope s ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative r disp).step s) := by
  intro rights
  have code (j : Nat) (bound : j < 4) : scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp fetch.2.2 j bound)
  exact ⟨_, .branch ⟨code, fetch, decoded, even⟩⟩

theorem ScopedSeedPhase.replay {bytes : List (Array UInt8)} {code : List Op} {s out : CPU} {events}
    {scope : BorrowScope} (place : SegmentAccess bytes code s out)
    (path : Replay bytes s.pc s code events out)
    (valid : (bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n) :
    ScopedSeedPhase scope s out := by
  intro rights
  have held (j : Nat) (bound : j < Crypto.Keccak256.byteLength bytes + 2) :
      scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp place.placement.executable j bound)
  exact ⟨events, .poly (BorrowedPolyTrace.fromPolyReplay path place.imageBytes place.executable place.placement held rights
    (place.dataRAM events path) valid decode)⟩

end Crypto.SHA512Block.RISCV64
