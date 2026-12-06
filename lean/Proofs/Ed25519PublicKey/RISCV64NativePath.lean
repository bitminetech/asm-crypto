import Proofs.Ed25519PublicKey.RISCV64PointPath
import Proofs.Ed25519PublicKey.RISCV64NativeCode
import Proofs.SHA512Block.RISCV64SeedSailProjection

namespace Crypto.Ed25519.PublicKey.RISCV64

open LeanRV64D (instruction)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (FrozenRun SeedRun unchangedMemory poly_to_aes)

abbrev NativePath := OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses unchangedMemory

private theorem shiftOf (decoded : Nat × instruction) (op : Crypto.X25519.Invert.RISCV64.Op)
    (project : Crypto.X25519.Invert.RISCV64.instruction decoded = some op) :
    nativeInstruction decoded = some (.core op) := by
  unfold nativeInstruction
  split
  next eq =>
    obtain ⟨width, ast⟩ := decoded
    simp only at eq
    subst ast
    simp [Crypto.X25519.Invert.RISCV64.instruction, Crypto.X25519.Invert.RISCV64.callerInstruction,
      aesInstruction, polyInstruction, chachaInstruction, hmacInstruction, shaInstruction, scalarOp,
      Crypto.RISCV64.SailPort.scalar, Crypto.RISCV64.SailPort.expanded] at project
  next => simp [project]

private theorem seedOp_lift (decoded : Nat × instruction) (op : Crypto.AES128CTR.RISCV64.Op)
    (project : aesInstruction decoded = some op) :
    Crypto.X25519.Invert.RISCV64.instruction decoded = some (.core op) := by
  unfold Crypto.X25519.Invert.RISCV64.instruction
  split
  next leaf eq =>
    have one := (Option.some.inj ((poly_to_aes decoded leaf eq).symm.trans project))
    rw [← one]
  next eq =>
    unfold Crypto.X25519.Invert.RISCV64.callerInstruction
    split
    next h =>
      obtain ⟨width, ast⟩ := decoded
      simp only at h
      subst ast
      simp [aesInstruction, polyInstruction, chachaInstruction, hmacInstruction, shaInstruction,
        scalarOp, Crypto.RISCV64.SailPort.scalar, Crypto.RISCV64.SailPort.expanded] at project
    next => simp [project]

theorem nativeProjection_of_aes (decoded : Nat × instruction) (op : Crypto.AES128CTR.RISCV64.Op)
    (project : aesInstruction decoded = some op) :
    nativeInstruction decoded = some (.core (.core op)) :=
  shiftOf decoded _ (seedOp_lift decoded op project)

theorem point_toNativePath {tick : Nat} {m final : Machine} {s out : CPU}
    {events : List (List Access)} (run : PointPath tick m s events final out) :
    NativePath tick m s events final out := by
  induction run with
  | nil => exact .nil _ _ _
  | @cons _ _ _ _ _ _ op ast _ decoded proj step _ ih =>
    exact .cons (op := NativeOp.core op) decoded (shiftOf (_, ast) op proj) step ih

theorem seed_toNativePath {tick : Nat} {m final : Machine} {s out : CPU}
    {events : List (List Access)} (run : SeedRun tick m s events final out) :
    NativePath tick m s events final out := by
  induction run with
  | nil => exact .nil _ _ _
  | @cons _ _ _ _ _ _ op ast _ decoded proj step _ ih =>
    exact .cons (op := NativeOp.core (.core op)) decoded (shiftOf (_, ast) _ (seedOp_lift _ op proj)) step ih

theorem NativePath.retime {tick : Nat} {m final : Machine} {s out : CPU}
    {events : List (List Access)} (run : NativePath tick m s events final out) (later : Nat) :
    NativePath later m s events final out := by
  induction run generalizing later with
  | nil => exact .nil _ _ _
  | cons decoded projected step _ ih => exact .cons decoded projected step (ih (later + 1))

theorem NativePath.append {tick later : Nat} {m mid final : Machine} {s next out : CPU}
    {one two : List (List Access)} (before : NativePath tick m s one mid next)
    (after : NativePath later mid next two final out) : NativePath tick m s (one ++ two) final out := by
  induction before with
  | nil => exact after.retime _
  | cons decoded projected step _ ih => exact .cons decoded projected step (ih after)

end Crypto.Ed25519.PublicKey.RISCV64
