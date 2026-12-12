import Proofs.Ed25519Sign.RISCV64Resources
import Proofs.Ed25519ScalarReduce.RISCVEqual

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Run Environment)
open Crypto.Baseline
open LeanRV64D (instruction)

abbrev AESOp := Crypto.AES128CTR.RISCV64.Op

def aesOp (op : AESOp) : NativeOp := .core (.core op)

private theorem polyToAES (width : Nat) (ast : instruction) (op : Crypto.Poly1305.RISCV64.Op)
    (project : polyInstruction (width, ast) = some op) :
    aesInstruction (width, ast) = some (.core op) := by
  unfold aesInstruction
  split
  all_goals first
    | simp only [Prod.snd] at *
      subst ast
      simp [polyInstruction, chachaInstruction, expanded, hmacInstruction, shaInstruction, scalarOp, Crypto.RISCV64.SailPort.scalar] at project
    | simpa [project]

private theorem aesProjection (decoded : Nat × instruction) (op : AESOp)
    (project : aesInstruction decoded = some op) :
    nativeInstruction decoded = some (aesOp op) := by
  rcases decoded with ⟨width, ast⟩
  unfold nativeInstruction
  split
  · simp only [Prod.snd] at *
    subst ast
    simp [aesInstruction, polyInstruction, chachaInstruction, expanded, hmacInstruction, shaInstruction, scalarOp, Crypto.RISCV64.SailPort.scalar] at project
  · unfold Crypto.X25519.Invert.RISCV64.instruction
    split
    · rename_i poly h
      have same := polyToAES width ast poly h
      rw [same] at project
      cases Option.some.inj project
      rfl
    · unfold Crypto.X25519.Invert.RISCV64.callerInstruction
      split
      · simp only [Prod.snd] at *
        subst ast
        simp [aesInstruction, polyInstruction, chachaInstruction, expanded, hmacInstruction, shaInstruction, scalarOp, Crypto.RISCV64.SailPort.scalar] at project
      · simp [project, aesOp]

theorem convertAES {scope : BorrowScope} {env : Environment scope} {tick m s events next out}
    (ran : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env.schedule tick m s events next out) :
    Run env tick m s events next out := by
  induction ran with
  | nil => exact .nil _ _ _
  | @cons tick m n next s out op ast events decoded project step _ ih =>
    exact .cons (op := aesOp op) decoded (aesProjection _ _ project) step ih

theorem convertPoly {scope : BorrowScope} {env : Environment scope} {tick m s events next out}
    (ran : OpSchedule polyInstruction Crypto.Poly1305.RISCV64.Op.width Crypto.Poly1305.RISCV64.Op.step
      Crypto.Poly1305.RISCV64.Op.accesses env.schedule tick m s events next out) :
    Run env tick m s events next out := by
  induction ran with
  | nil => exact .nil _ _ _
  | @cons tick m n next s out op ast events decoded project step _ ih =>
    exact .cons (op := aesOp (.core op)) decoded (aesProjection _ _ (polyToAES _ _ _ project)) step ih

#print axioms convertAES
#print axioms convertPoly

end Crypto.Ed25519.Sign.RISCV64
