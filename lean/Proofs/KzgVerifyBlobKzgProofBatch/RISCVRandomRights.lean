import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomSerial

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash
open Crypto.Baseline (BorrowScope Authority Address)
open Crypto.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.Kzg.Challenge.RISCV64 (SerialPath)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.BlsG2Uncompress.RISCV64 (Stable)

variable {base : Addr} {s u : CPU} {m : Crypto.Reference.ByteList} {l : Log}

theorem Run.serial (h : Run base m s u l) (place : CallerPlacement base s m.size) :
    SerialPath s l u := by
  obtain ⟨serial,path,perms,_,_⟩ := sha_call_path h.entry
  have exit := path.to_first_return perms (call_has_return m.bytes.size)
  rw [call_instruction_count] at exit
  have e : runUntilReturn base s (callSteps m.bytes.size) = some serial := exit
  rw [h.returned] at e
  obtain rfl := Option.some.inj e
  rw [h.shape]
  refine .hash path perms ⟨call_has_return _,place.imageWindow,h.entry.imageAligned,place.fetchExecutable,
    place.access_trace h.entry,?_,?_⟩
  · simpa [h.entry.pc] using sha_entry_boundary
  · intro j hj
    have read := h.entry.imageRead
    simp only [Arm64.Memory.canRead,Bool.and_eq_true] at read
    exact (allPerm_true_iff _ (·.r) _ _).mp read.1 j hj

theorem Run.stable (h : Run base m s u l) (place : CallerPlacement base s m.size) :
    Stable s u := by
  have kept := (h.serial place).access
  refine ⟨kept.perms,kept.reads,?_⟩
  intro q ro
  apply h.returns.frame
  · intro hit
    have own := h.entry.stackWrite q hit
    simp [Arm64.Memory.canWrite,Arm64.Memory.allPerm,ro] at own
  · intro hit
    have own := h.entry.outputWrite q hit
    simp [Arm64.Memory.canWrite,Arm64.Memory.allPerm,ro] at own

#print axioms Run.serial
#print axioms Run.stable
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash
