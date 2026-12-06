import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.SHA512Block.RISCV64BorrowedSHA

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (SeedBorrowedTrace ScopedSeedPhase)

theorem BorrowedSailTrace.fromSeed {P : Addr → Prop} {s out events}
    (path : SeedBorrowedTrace P s events out) : BorrowedSailTrace P s events out := by
  induction path with
  | poly trace => exact .fromPoly trace
  | @branch s r disp ready =>
    let op : NativeOp := .core (.core (.branchNonnegative r disp))
    have instruction : BorrowedInstruction P s op := by
      refine ⟨ready.code, ready.fetch, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro m profile
        obtain ⟨ast, decoded, projected⟩ := ready.decoded m profile
        exact ⟨ast, decoded, nativeProjection_of_aes _ _ projected⟩
      · change [Access.fetch s.pc 4].all (Access.permitted s.mem) = true
        simp [Access.permitted, ready.fetch.1, ready.fetch.2.2]
      · intro a present data
        change a ∈ [Access.fetch s.pc 4] at present
        obtain rfl := List.mem_singleton.mp present
        cases data
      · intro a present
        change a ∈ [Access.fetch s.pc 4] at present
        obtain rfl := List.mem_singleton.mp present
        exact ready.code
      · exact beq_iff_eq.mpr ready.even
    exact .step instruction (.nil _)
  | append _ _ first last => exact first.append last

theorem BorrowedPhase.fromSeed {scope : Crypto.Baseline.BorrowScope} {s out}
    (path : ScopedSeedPhase scope s out) (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s out := by
  obtain ⟨events, serial⟩ := path rights
  exact ⟨events, .fromSeed serial⟩

end Crypto.Ed25519.PublicKey.RISCV64
