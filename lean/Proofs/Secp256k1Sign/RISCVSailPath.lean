import Proofs.Secp256k1Sign.RISCVScope
import Proofs.Secp256k1Sign.RISCVSail
import Proofs.HMACSHA256.RISCV64SailObserved

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64
open Crypto.Keccak256 (byteLength)
open PointAdd.RISCV64 (fieldImage)
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000

/-- Concatenate complete Sail retirements without resetting the machine or the scheduler. -/
inductive SailPath (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil {k m s} : SailPath base env k m s [] m s
  | scalar {k m s first n u last f t}
      (head : SailRun env k m s first n u)
      (tail : SailPath base env (k + first.length) n u last f t) :
      SailPath base env k m s (first ++ last) f t
  | product {k m s first n u last f t}
      (head : PointMul.RISCV64.SailRun env k m s first n u)
      (tail : SailPath base env (k + first.length) n u last f t) :
      SailPath base env k m s (first ++ last) f t
  | field {k m s first n u last f t}
      (head : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env k m s first n u)
      (tail : SailPath base env (k + first.length) n u last f t) :
      SailPath base env k m s (first ++ last) f t
  | digest {k m s first n u last f t}
      (head : LinkedSailRun (base + destination .mac) env k m s first n u)
      (tail : SailPath base env (k + first.length) n u last f t) :
      SailPath base env k m s (first ++ last) f t

theorem SailPath.append {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {k m s first n u last f t} (a : SailPath base env k m s first n u)
    (b : SailPath base env (k + first.length) n u last f t) :
    SailPath base env k m s (first ++ last) f t := by
  induction a with
  | nil => simpa using b
  | scalar head _ ih =>
    rw [List.append_assoc]
    rw [List.length_append, ← Nat.add_assoc] at b
    exact .scalar head (ih b)
  | product head _ ih =>
    rw [List.append_assoc]
    rw [List.length_append, ← Nat.add_assoc] at b
    exact .product head (ih b)
  | field head _ ih =>
    rw [List.append_assoc]
    rw [List.length_append, ← Nat.add_assoc] at b
    exact .field head (ih b)
  | digest head _ ih =>
    rw [List.append_assoc]
    rw [List.length_append, ← Nat.add_assoc] at b
    exact .digest head (ih b)

end Crypto.Secp256k1.Sign.RISCV64
