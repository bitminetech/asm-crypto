import Proofs.Ed25519Sign.RISCV64RootStage

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr Access CPU memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure StageLocals (base : Addr) (root current : CPU) : Prop where
  stack : current.reg 2#5 = root.reg 2#5 - 592#64
  message : current.reg 8#5 = root.reg 11#5
  signature : current.reg 9#5 = root.reg 12#5
  modulus : current.reg 18#5 = base + 6216#64

theorem ChildEntry.locals {stage base root before out} (abi : ChildEntry stage base before out)
    (ne : stage ≠ .expand) {offset}
    (cursor : Cursor base root before offset) : StageLocals base root out := by
  have holds : (out.reg 8#5, out.reg 9#5, out.reg 18#5) =
      (before.reg 8#5, before.reg 9#5, before.reg 18#5) := by
    cases stage <;> first | exact False.elim (ne rfl) | exact abi.holds
  exact ⟨abi.stack.trans cursor.stack, (congrArg Prod.fst holds).trans cursor.message,
    (congrArg (fun x : Addr × Addr × Addr => x.2.1) holds).trans cursor.signature,
    (congrArg (fun x : Addr × Addr × Addr => x.2.2) holds).trans cursor.modulus⟩

theorem StageLocals.returned {base root before out offset} (locals : StageLocals base root before)
    (pc : out.pc = base + BitVec.ofNat 64 offset) (stack : out.reg 2#5 = before.reg 2#5)
    (saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = before.reg (frameSlot i.val).register) :
    Cursor base root out offset :=
  ⟨pc, stack.trans locals.stack,
    (show out.reg 8#5 = before.reg 8#5 from saved ⟨1, by decide⟩).trans locals.message,
    (show out.reg 9#5 = before.reg 9#5 from saved ⟨2, by decide⟩).trans locals.signature,
    (show out.reg 18#5 = before.reg 18#5 from saved ⟨3, by decide⟩).trans locals.modulus⟩

theorem pairedDispatch {base rootA rootB scopeA scopeB}
    {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (left : Progress a envA tick events m s) (right : Progress b envB tick events n t)
    (stage : Stage) (atA : s.pc = base + BitVec.ofNat 64 (stageStart stage))
    (atB : t.pc = base + BitVec.ofNat 64 (stageStart stage)) :
    ∃ nextA nextB u v tail,
      Progress a envA tick (events ++ tail) nextA u ∧ Progress b envB tick (events ++ tail) nextB v ∧
      ChildEntry stage base s u ∧ ChildEntry stage base t v ∧
      (∀ p, scopeA.protected p → u.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → v.mem.read8 p = t.mem.read8 p) ∧ StageFacts s t u v tail.length 16 := by
  obtain ⟨nextA, u, ranA, abiA, platformA, bytesA⟩ := left.dispatch stage atA
  obtain ⟨nextB, v, ranB, abiB, platformB, bytesB⟩ := right.dispatch stage atB
  have same := dispatchTrace stage (atA.trans atB.symm)
  exact ⟨nextA, nextB, u, v, _, ranA, (congrArg (events ++ ·) same).symm ▸ ranB, abiA, abiB, bytesA, bytesB,
    ⟨by rw [Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]; cases stage <;> decide +kernel,
      platformA, platformB⟩⟩

theorem workByte_kept {scope child} {env : Environment scope} {tick m s events next out p}
    (run : Run env tick m s events next out) (owner : Owned child events)
    (held : scope.protected p) (outside : ¬child.exclusive p) :
    out.mem.read8 p = s.mem.read8 p :=
  read8_of_cell p (run.keepsCell held (fun e h access seen hWrite =>
    outside ((owner e h access seen).2.1 p hWrite)))

end Crypto.Ed25519.Sign.RISCV64
