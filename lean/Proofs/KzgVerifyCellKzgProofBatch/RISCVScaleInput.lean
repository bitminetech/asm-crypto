import Proofs.KzgFrPow.RISCVEqual
import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleEnter

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)

attribute [local irreducible] args tested

private theorem call_mem (c : Context) (z : CPU) :
    (launch c .pow z).mem = z.mem := by
  have eq (b : CellRoutine.Call) : (Calls.entered b c.base z).mem = z.mem := by
    simp (config := {decide := true}) [Calls.entered,CPU.put]
  exact eq _

private theorem enter_mem (c : Context) (s : CPU) :
    (entered c s).mem = (args (tested s)).mem :=
  call_mem c (args (tested s))

attribute [local irreducible] entered
theorem Visit.inputFrame (h : Visit c l v p y es u i s) :
    Layout.StackOnly (stack u) s.mem (entered c s).mem := by
  rw [enter_mem,h.ready.2.1]
  exact fun _ _ => rfl

theorem Visit.inputs (h : Visit c l v p y es u i s) :
    Scaling.Progress l v y es i (entered c s).mem := by
  have room := h.cursor.bank.room
  exact h.cursor.progress.move room (fun q hit _ => h.inputFrame q (fun bad => room.space.scratch q ⟨bad,hit⟩))

open Crypto.Kzg.FrPow.RISCV64 (exponentAt exponentInput)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

theorem raw (s : CPU) (p : Address) :
    (readLimbs s.mem p).value = BatchInverse.residue s.mem p := by
  rfl

theorem Visit.exp (h : Visit c l v p y es u i s) :
    exponentAt (entered c s) = FrPow.ExponentWords.ofNat 64 := by
  rw [exponentAt,raw,exponentInput,show (entered c s).reg 11#5 = _ from h.fields.2.1]
  exact congrArg FrPow.ExponentWords.ofNat h.inputs.exp

#print axioms Visit.inputFrame
#print axioms Visit.inputs
#print axioms raw
#print axioms Visit.exp
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
