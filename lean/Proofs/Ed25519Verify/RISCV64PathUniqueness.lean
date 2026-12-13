import Proofs.Ed25519Verify.RISCV64Cursor

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace BorrowedInstruction NativeOp)

private theorem sameOperation {P : Addr → Prop} {s : CPU} {a b : NativeOp}
    (x : BorrowedInstruction P s a) (y : BorrowedInstruction P s b)
    (m : Machine) (profile : DecodeProfile m) : a = b := by
  obtain ⟨opA, decA, readyA⟩ := x.decoded m profile
  obtain ⟨opB, decB, readyB⟩ := y.decoded m profile
  have agree := Prod.mk.inj (Option.some.inj (decA.symm.trans decB))
  have op : opA = opB := by cases agree.2; rfl
  rw [agree.1, op, readyB] at readyA
  exact (Option.some.inj readyA).symm

theorem uniqueClosedPath {P : Addr → Prop} {s x y : CPU} {a b : List (List Access)}
    (left : BorrowedSailTrace P s a x) (right : BorrowedSailTrace P s b y)
    (lastL : ¬P x.pc) (lastR : ¬P y.pc) (m : Machine) (profile : DecodeProfile m) :
    a = b ∧ x = y := by
  induction left generalizing b y with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl⟩
    | step path _ =>
      exact False.elim (lastL (by simpa only [BitVec.add_zero] using path.code 0 (by decide)))
  | step path tail ih =>
    cases right with
    | nil =>
      exact False.elim (lastR (by simpa only [BitVec.add_zero] using path.code 0 (by decide)))
    | step other rest =>
      have choose := sameOperation path other m profile
      subst_vars
      obtain ⟨events, result⟩ := ih rest lastL lastR
      exact ⟨congrArg (_ :: ·) events, result⟩


theorem uniqueSchedule {α : Type} {project : Nat × LeanRV64D.instruction → Option α}
    {width : α → Nat} {run : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : Crypto.RISCV64.MemorySchedule P}
    {tick m s ev er nextA nextB a b}
    (left : OpSchedule project width run observe env tick m s ev nextA a)
    (right : OpSchedule project width run observe env tick m s er nextB b)
    (length : ev.length = er.length) :
    nextA = nextB ∧ a = b := by
  induction left generalizing er nextB b with
  | nil =>
    cases right
    · exact ⟨rfl, rfl⟩
    · simp at length
  | @cons tick m next final s a op ast events dec proj step tail ih =>
    cases right with
    | nil => simp at length
    | @cons _ _ nextB _ _ _ otherOp otherAst _ other pr stepped rest =>
      have decode := Prod.mk.inj (Option.some.inj (dec.symm.trans other))
      have opcode : ast = otherAst := by cases decode.2; rfl
      have decoded : project (width op, ast) = some otherOp := by rwa [decode.1, opcode]
      have operation := Option.some.inj (proj.symm.trans decoded)
      cases operation
      subst_vars
      have machine := (EStateM.Result.ok.inj (step.symm.trans stepped)).2
      subst_vars
      exact ih rest (Nat.succ.inj length)

end Crypto.Ed25519.Verify.RISCV64
