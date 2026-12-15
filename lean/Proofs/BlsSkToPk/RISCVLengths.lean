import Proofs.BlsSkToPk.RISCVPlatform
import Proofs.BlsSkToPk.RISCVRestoreTrace
import Proofs.BlsSkToPk.RISCVRestore

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op observations execute)
open Crypto.BlsG1Mul.Standard.RISCV64 (roundCopy)
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

theorem lens : capture.length = 18 ∧ generatorSetup.length = 5 ∧ roundCopy.length = 6 ∧
    oneSetup.length = 5 ∧ mulArgs.length = 3 ∧ compressArgs.length = 2 ∧ success.length = 1 ∧
    restore.length = 15 := by decide +kernel

theorem ops_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => simp only [observations,List.length_cons,ih]

theorem block_length (s : CPU) (n : Nat) : (blockTrace s n).length = n*6 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [blockTrace,List.length_append,ih,ops_length,lens.2.2.1];omega

theorem events_length (s : CPU) (c : Child) : (c.events s).length = 1 := rfl

theorem parse_length {s : CPU} {e} (h : ParseRun s e) : e.length ≤ 142 := by
  obtain ⟨a,b,c,p,rfl⟩ := h.parts
  have len : ∀ ok, (BlsSecretKey.RISCV64.path ok).length ≤ 123 := by decide +kernel
  rw [List.length_append,p.full.event_count,launchTrace,List.length_append,ops_length,lens.1,events_length]
  have x := len (accepted (key s))
  omega

theorem prefix_length {s : CPU} {e} (h : ParseRun s e) : (prefixTrace s e).length ≤ 265 := by
  obtain ⟨_,a,_,b,c,_⟩ := lens
  have x := parse_length h
  simp only [prefixTrace,mulTrace,prepareTrace,generatorTrace,oneTrace,List.length_append,List.length_cons,
    List.length_nil,block_length,ops_length,events_length,a,b,c]
  omega

theorem compress_length (s : CPU) : (compressTrace s).length = 3 := by
  rw [compressTrace,List.length_append,ops_length,events_length,lens.2.2.2.2.2.1]
theorem success_length (s : CPU) : (observations success s).length = 1 :=
  (ops_length _ _).trans lens.2.2.2.2.2.2.1
theorem restore_length (s : CPU) : (observations restore s).length = 15 :=
  (ops_length _ _).trans lens.2.2.2.2.2.2.2

end Crypto.BlsSkToPk.RISCV64
