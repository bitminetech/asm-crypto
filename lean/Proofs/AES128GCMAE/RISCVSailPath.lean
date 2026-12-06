import Proofs.AES128GCMAE.RISCVWrapper
import Proofs.AES128CTR.RISCV64SailImages
import Proofs.AES128GHASH.RISCV64.ScheduledSail

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (CtrSailRun)
open AES128GHASH.RV64 (GhashOp ScheduledSail)

inductive SailPath {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | done (tick : Nat) (m : Machine) (s : CPU) : SailPath env tick m s [] m s
  | aes {tick : Nat} {first middle last : Machine} {s t out : CPU} {head tail : List (List Access)}
      (earlier : CtrSailRun env tick first s head middle t)
      (later : SailPath env (tick + head.length) middle t tail last out) :
      SailPath env tick first s (head ++ tail) last out
  | hash {tick : Nat} {first middle last : Machine} {s t out : CPU} {ops : List GhashOp}
      {head tail : List (List Access)} (earlier : ScheduledSail env tick first s ops head middle t)
      (later : SailPath env (tick + head.length) middle t tail last out) :
      SailPath env tick first s (head ++ tail) last out

theorem SailPath.append {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {first middle last : Machine} {s t out : CPU} {head tail : List (List Access)}
    (before : SailPath env tick first s head middle t)
    (after : SailPath env (tick + head.length) middle t tail last out) :
    SailPath env tick first s (head ++ tail) last out := by
  induction before with
  | done => simpa only [List.length_nil, Nat.add_zero, List.nil_append] using after
  | aes earlier _ ih =>
    rw [List.append_assoc]
    exact .aes earlier (ih (by simpa only [List.length_append, Nat.add_assoc] using after))
  | hash earlier _ ih =>
    rw [List.append_assoc]
    exact .hash earlier (ih (by simpa only [List.length_append, Nat.add_assoc] using after))

theorem WrapperSchedule.sail_path {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)} (run : WrapperSchedule base env tick s events out)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailPath env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  obtain ⟨final, actual, related, platform⟩ := run.to_sail board view
  have witnessed : SailPath env tick m s (events ++ []) final out := .aes actual (.done _ _ _)
  exact ⟨final, by simpa only [List.append_nil] using witnessed, related, platform⟩

theorem scheduled_aes_path {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {first final : Machine} {s out : CPU} {events : List (List Access)}
    (run : CtrSailRun env tick first s events final out) : SailPath env tick first s events final out := by
  have path : SailPath env tick first s (events ++ []) final out := .aes run (.done _ _ _)
  simpa only [List.append_nil] using path

theorem scheduled_hash_path {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {first final : Machine} {s out : CPU} {ops : List GhashOp} {events : List (List Access)}
    (run : ScheduledSail env tick first s ops events final out) : SailPath env tick first s events final out := by
  have path : SailPath env tick first s (events ++ []) final out := .hash run (.done _ _ _)
  simpa only [List.append_nil] using path

end Crypto.AES128GCMAE.RISCV64
