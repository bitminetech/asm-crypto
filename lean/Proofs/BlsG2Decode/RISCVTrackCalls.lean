import Proofs.BlsG2Decode.RISCVTracked
import Proofs.BlsG2Uncompress.RISCVAmbientResult
import Proofs.BlsG2InSubgroup.RISCVComplete

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Retirement retire_ops)
open Crypto.BlsG1Decode.RISCV64 (Projection NativeRun NoWrite)
open Crypto.BlsFpInverse.RISCV64.Standard (linkInstruction linkStep callEvents)

variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
  {m n k : Machine} {s t u : CPU} {e f : List (List Access)}

open Crypto.BlsClearCofactor.RISCV64 (Ambient)
variable {sc : BorrowScope} {sched : MemorySchedule sc.protected} {base : Addr}

theorem track_power (run : BlsFpPow.RISCV64.Standard.SailPath env tick m s e n t) :
    Tracked env tick m s e n t := by
  induction run with
  | done => exact .nil ..
  | wrapper a _ ih => exact (Tracked.ops .exponent a).append ih
  | product a _ ih => exact (Tracked.ops .poly a).append ih

theorem track_inverse (run : BlsFpInverse.RISCV64.Standard.EnclosingSail sched base tick m s e n t) :
    Tracked sched tick m s e n t := by
  obtain ⟨front, middle, back, _, _, _, before, entered, after, rfl, a, link, rfl, b, d⟩ := run
  exact (Tracked.ops .poly a).append
    ((Tracked.link base link).append ((track_power b).append (.ops .poly d)))

theorem track_fp2 (run : BlsFp2Inverse.RISCV64.SailPath sched base tick m s e n t) :
    Tracked sched tick m s e n t := by
  induction run with
  | empty => exact .nil ..
  | segment h => exact .ops .aes h
  | inverse h => exact track_inverse h
  | append _ _ a b => exact a.append b

theorem track_affine (run : BlsG2Affine.RISCV64.SailPath sched base tick m s e n t) :
    Tracked sched tick m s e n t := by
  induction run with
  | nil => exact .nil ..
  | segment h => exact .ops .aes h
  | inverse h => exact track_fp2 h
  | append _ _ a b => exact a.append b

theorem track_mul (run : BlsPsi.RISCV64.MultiplySailPath env tick m s e n t) :
    Tracked env tick m s e n t := by
  induction run with
  | nil => exact .nil ..
  | segment h _ ih => exact (Tracked.ops .aes h).append ih

theorem track_psi (run : BlsPsi.RISCV64.SailPath sched base tick m s e n t) :
    Tracked sched tick m s e n t := by
  induction run with
  | wrapper a | negate a => exact .ops .aes a
  | affine a => exact track_affine a
  | multiply a => exact track_mul a
  | append _ _ front back => exact front.append back

theorem track_subgroup {origin a b : CPU} {ctx : Ambient sc}
    (run : BlsG2InSubgroup.RISCV64.Physical origin ctx tick m a s e n b t) :
    Tracked ctx.schedule tick m s e n t := by
  induction run with
  | arithmetic _ _ h => exact .ops .scalar h
  | psi _ _ h => exact (track_psi h).adapt rfl
  | psi2 _ _ h => exact (track_affine h).adapt rfl
  | append _ _ x y => exact x.append y

theorem track_parser (run : BlsG2Uncompress.RISCV64.Scheduled sched tick m s e n t) :
    Tracked sched tick m s e n t := by
  induction run with
  | nil => exact .nil ..
  | scalar run => exact .ops .aes run
  | poly run => exact .ops .poly run
  | power run => exact track_power run
  | inverse run => exact track_inverse run
  | append _ _ a b => exact a.append b

#print axioms track_power
#print axioms track_inverse
#print axioms track_fp2
#print axioms track_affine
#print axioms track_mul
#print axioms track_psi
#print axioms track_subgroup
#print axioms track_parser

end Crypto.BlsG2Decode.RISCV64
