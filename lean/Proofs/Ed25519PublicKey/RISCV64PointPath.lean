import Proofs.SHA512Block.RISCV64BlockSchedule
import Proofs.X25519Invert.RISCV64SailRetire

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (FrozenRun unchangedMemory)

abbrev PointPath :=
  OpSchedule Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.Op.width
    Crypto.X25519.Invert.RISCV64.Op.step Crypto.X25519.Invert.RISCV64.Op.accesses unchangedMemory

theorem frozen_toPointPath {tick : Nat} {m final : Machine} {s out : CPU}
    {events : List (List Access)} (run : FrozenRun tick m s events final out) :
    PointPath tick m s events final out := by
  induction run with
  | nil => exact .nil _ _ _
  | @cons _ _ _ _ _ _ op ast _ decoded projected step _ ih =>
    apply OpSchedule.cons (op := Crypto.X25519.Invert.RISCV64.Op.core (.core op)) decoded _ step ih
    change Crypto.X25519.Invert.RISCV64.instruction (op.width, ast) = _
    simp [Crypto.X25519.Invert.RISCV64.instruction, projected]

theorem PointPath.retime {tick : Nat} {m final : Machine} {s out : CPU}
    {events : List (List Access)} (run : PointPath tick m s events final out) (later : Nat) :
    PointPath later m s events final out := by
  induction run generalizing later with
  | nil => exact .nil _ _ _
  | cons decoded projected step _ ih => exact .cons decoded projected step (ih (later + 1))

theorem PointPath.append {tick later : Nat} {m mid final : Machine} {s next out : CPU}
    {one two : List (List Access)} (before : PointPath tick m s one mid next)
    (after : PointPath later mid next two final out) : PointPath tick m s (one ++ two) final out := by
  induction before with
  | nil => exact after.retime _
  | cons decoded projected step _ ih => exact .cons decoded projected step (ih after)

end Crypto.Ed25519.PublicKey.RISCV64
