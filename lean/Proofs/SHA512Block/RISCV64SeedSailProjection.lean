import Proofs.SHA512Block.RISCV64BlockSchedule
import Models.RISCV64SailDecodeAES

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort
open LeanRV64D (instruction)

theorem poly_to_aes (decoded : Nat × instruction) (op : Crypto.Poly1305.RISCV64.Op)
    (projected : polyInstruction decoded = some op) :
    aesInstruction decoded = some (.core op) := by
  unfold aesInstruction
  split
  next h =>
    rcases decoded with ⟨width, ast⟩
    simp only at h
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, shaInstruction, scalarOp, Crypto.RISCV64.SailPort.scalar,
      Crypto.RISCV64.SailPort.expanded] at projected
  next h =>
    rcases decoded with ⟨width, ast⟩
    simp only at h
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, shaInstruction, scalarOp, Crypto.RISCV64.SailPort.scalar,
      Crypto.RISCV64.SailPort.expanded] at projected
  next h =>
    rcases decoded with ⟨width, ast⟩
    simp only at h
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, shaInstruction, scalarOp, Crypto.RISCV64.SailPort.scalar,
      Crypto.RISCV64.SailPort.expanded] at projected
  next h =>
    rcases decoded with ⟨width, ast⟩
    simp only at h
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, shaInstruction, scalarOp, Crypto.RISCV64.SailPort.scalar,
      Crypto.RISCV64.SailPort.expanded] at projected
  next => simp [projected]

abbrev SeedRun :=
  OpSchedule aesInstruction Crypto.AES128CTR.RISCV64.Op.width Crypto.AES128CTR.RISCV64.Op.step
    Crypto.AES128CTR.RISCV64.Op.accesses unchangedMemory

theorem FrozenRun.toSeedRun {tick : Nat} {m final : Machine} {s out : CPU}
    {events : List (List Access)} (run : FrozenRun tick m s events final out) :
    SeedRun tick m s events final out := by
  induction run with
  | nil => exact .nil _ _ _
  | @cons _ _ _ _ _ _ op ast _ decoded projected step _ ih =>
    exact .cons (op := Crypto.AES128CTR.RISCV64.Op.core op) decoded (poly_to_aes (_,ast) _ projected) step ih

theorem SeedRun.retime {tick : Nat} {m final : Machine} {s out : CPU}
    {events : List (List Access)} (run : SeedRun tick m s events final out) (later : Nat) :
    SeedRun later m s events final out := by
  induction run generalizing later with
  | nil => exact .nil _ _ _
  | cons decoded projected step _ ih => exact .cons decoded projected step (ih (later + 1))

theorem SeedRun.append {tick later : Nat} {m mid final : Machine} {s next out : CPU}
    {one two : List (List Access)} (before : SeedRun tick m s one mid next)
    (after : SeedRun later mid next two final out) : SeedRun tick m s (one ++ two) final out := by
  induction before with
  | nil => exact after.retime _
  | cons decoded projected step _ ih => exact .cons decoded projected step (ih after)

end Crypto.SHA512Block.RISCV64
