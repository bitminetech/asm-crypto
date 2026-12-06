import Proofs.Ed25519ScalarMul.RISCV64Invocation

namespace Crypto.Ed25519.ScalarMul.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op DataGrants execute dataGrants_append)
open Crypto.P256.ModMul.RISCV64 (CallGrants stackSaves restore call_grants save_grants savedStack)
open Crypto.X25519.Add.RISCV64 (scalar)

private theorem permutationData (s : CPU) : DataGrants reorder s := by
  simp [reorder, move, DataGrants, scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

private theorem statusData (s : CPU) : DataGrants [setStatus] s := by
  simp [setStatus, DataGrants, scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem restoreData (s : CPU) : DataGrants restore s ↔ DataGrants restore (setStatus.step s) := by
  simp (config := {decide := true}) [restore, setStatus, Crypto.P256.ModMul.RISCV64.load, DataGrants, scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses]

private theorem executeStatus (s : CPU) : execute [setStatus] s = setStatus.step s := rfl

attribute [local irreducible] DataGrants execute reordered core Crypto.P256.ModMul.RISCV64.program

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem nativeGrants (s : CPU) (can : CallGrants (reordered s)) : DataGrants program s := by
  let saved : CPU := execute stackSaves (reordered s)
  let finished : CPU := execute core saved
  have old := call_grants (reordered s) can
  rw [show Crypto.P256.ModMul.RISCV64.program = stackSaves ++ core ++ restore from split_old,
    dataGrants_append, dataGrants_append, run_append] at old
  have body : DataGrants core saved := old.1.2
  have restoreOld : DataGrants restore finished := old.2
  have stack : savedStack (reordered s) = savedStack s := by simp [savedStack, reorder_effect]
  have saves : DataGrants stackSaves s := save_grants s (fun n al fit => by
    simpa only [stack, reorder_memory] using can.stackWrite n al fit)
  have arranged : execute (stackSaves ++ reorder) s = saved := by rw [run_append]; exact reorderedSaves s
  have begins : DataGrants (stackSaves ++ reorder) s :=
    (dataGrants_append _ _ _).mpr ⟨saves, permutationData _⟩
  have computes : DataGrants ((stackSaves ++ reorder) ++ core) s := by
    apply (dataGrants_append _ _ _).mpr
    exact ⟨begins, arranged ▸ body⟩
  have written : execute ((stackSaves ++ reorder) ++ core) s = finished := by
    rw [run_append, arranged]
  have status : DataGrants (((stackSaves ++ reorder) ++ core) ++ [setStatus]) s :=
    (dataGrants_append _ _ _).mpr ⟨computes, statusData _⟩
  have returns : DataGrants restore (execute (((stackSaves ++ reorder) ++ core) ++ [setStatus]) s) := by
    rw [run_append, written, executeStatus]
    exact (restoreData finished).mp restoreOld
  exact (dataGrants_append _ _ _).mpr ⟨status, returns⟩

end Crypto.Ed25519.ScalarMul.RISCV64
