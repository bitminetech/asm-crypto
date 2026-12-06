import Proofs.Ed25519PublicKey.RISCV64SHAFinalDispatch

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private def repeatCopy : Nat → List Op
  | 0 => []
  | n + 1 => repeatCopy n ++ seedCopyCycle

private theorem repeatCopy_exec (s : CPU) (n : Nat) :
    runSeedCopy s n = execute (repeatCopy n) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runSeedCopy, repeatCopy, execute_append, ih]

def seedUpdateOps : List Op :=
  callerEnter 0 ++ seedUpdateInitial ++ seedUpdateCheckBlocks ++ seedUpdateCopySetup ++ repeatCopy 32 ++
    [seedCopyGuard] ++ seedFinalizeStatus ++ callerLeave 0

set_option maxRecDepth 8192 in
theorem seedUpdateReturned_execute (s : CPU) : seedUpdateReturned s = execute seedUpdateOps s := by
  have guard (p : CPU) : seedCopyAfterGuard p = execute [seedCopyGuard] p := rfl
  simp only [seedUpdateOps, execute_append, seedUpdateReturned, seedUpdateReturning, seedUpdateBody,
    seedUpdateExit, guard, repeatCopy_exec, seedUpdateBeforeCopy, seedUpdateBeforeCopySetup,
    seedUpdateBeforeBlocks, seedUpdateEntered]

def toFinalEntry : List Op := toUpdateDescriptor ++ seedUpdateInitial ++ seedUpdateCheckBlocks ++
  seedUpdateCopySetup ++ repeatCopy 32 ++ [seedCopyGuard] ++ seedFinalizeStatus ++ callerLeave 0 ++ seedWrapperFinal

set_option maxRecDepth 8192 in
theorem finalEntry_execute (s : CPU) :
    seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s)) = execute toFinalEntry s := by
  have call (u : CPU) : seedWrapperFinalEntry u = execute seedWrapperFinal (seedUpdateReturned (seedWrapperUpdateEntry u)) := rfl
  rw [call, seedUpdateReturned_execute, toFinalEntry]
  simp only [execute_append, seedUpdateOps, ← updateDescriptor_execute, seedUpdateEntered]

end Crypto.Ed25519.PublicKey.RISCV64
