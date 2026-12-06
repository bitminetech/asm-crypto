import Proofs.AES128GCMAD.RISCVWrapper
import Proofs.AES128GCMAE.RISCVSailPath

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.AES128GCMAE.RISCV64 (SailPath)

theorem WrapperSchedule.sail_path {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)} (run : WrapperSchedule base env tick s events out)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailPath env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  obtain ⟨final, actual, related, platform⟩ := run.to_sail board view
  have witnessed : SailPath env tick m s (events ++ []) final out := .aes actual (.done _ _ _)
  exact ⟨final, by simpa only [List.append_nil] using witnessed, related, platform⟩

end Crypto.AES128GCMAD.RISCV64
