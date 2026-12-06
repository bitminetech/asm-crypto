import Proofs.SHA512Block.RISCV64FirstRoundSail

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op)

abbrev FrozenRun :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses unchangedMemory

theorem frozen_retime {tick : Nat} {machine final : Machine} {s out : CPU}
    {events : List (List Access)} (run : FrozenRun tick machine s events final out)
    (later : Nat) : FrozenRun later machine s events final out := by
  induction run generalizing later with
  | nil => exact .nil _ _ _
  | cons decoded projection step _ ih => exact .cons decoded projection step (ih (later + 1))

theorem frozen_append {leftTick rightTick : Nat} {m middle final : Machine}
    {s previous out : CPU} {front back : List (List Access)}
    (earlier : FrozenRun leftTick m s front middle previous)
    (later : FrozenRun rightTick middle previous back final out) :
    FrozenRun leftTick m s (front ++ back) final out := by
  induction earlier with
  | nil => exact frozen_retime later _
  | cons decoded projection step _ ih => exact .cons decoded projection step (ih later)

end Crypto.SHA512Block.RISCV64
