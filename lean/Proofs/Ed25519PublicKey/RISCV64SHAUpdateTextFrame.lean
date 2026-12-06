import Proofs.Ed25519PublicKey.RISCV64SHAUpdateReturnAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private theorem guard_execute (s : CPU) : seedCopyAfterGuard s = execute [seedCopyGuard] s := rfl

set_option maxRecDepth 8192 in
theorem copyPlacement_keepsText {image : List (Array UInt8)} {base : Addr} {extent n : Nat} {s : CPU}
    (copy : SeedCopyPlacement s) (text : CallerText image base extent s) (fit : n ≤ 32) :
    CallerText image base extent (runSeedCopy s n) := by
  induction n with
  | zero => exact text
  | succ n ih =>
    let i : Fin 32 := ⟨n, by omega⟩
    have before := ih (by omega)
    have guarded := before.segment (copy.guard i.castSucc) (by decide +kernel) (guard_execute (runSeedCopy s n))
    have moved := guarded.segment (copy.byteMove i) (by decide +kernel) rfl
    exact move_then_jump s n ▸ moved

attribute [local irreducible] runSeedCopy execute in
set_option maxRecDepth 8192 in
theorem updatePlacement_keepsText {image : List (Array UInt8)} {base : Addr} {extent : Nat} {s : CPU}
    (placement : SeedUpdateCallPlacement s) (text : CallerText image base extent s) :
    CallerText image base extent (seedUpdateReturned s) := by
  have saved := text.segment placement.save (by decide +kernel) rfl
  have start := saved.segment placement.body.initial (by decide +kernel) rfl
  have blocks := start.segment placement.body.noBlocks (by decide +kernel) rfl
  have before := blocks.segment placement.body.copySetup (by decide +kernel) rfl
  have moved := copyPlacement_keepsText placement.body.copy before (show 32 ≤ 32 by decide)
  have done := moved.segment (placement.body.copy.guard ⟨32, by decide⟩) (by decide +kernel)
    (guard_execute (runSeedCopy (seedUpdateBeforeCopy (seedUpdateEntered s)) 32))
  have status := done.segment placement.status (by decide +kernel) rfl
  exact status.segment placement.tail (by decide +kernel) rfl

end Crypto.Ed25519.PublicKey.RISCV64
