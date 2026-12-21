import Proofs.KzgFft.X86Returned
import Proofs.KzgVerifyCellKzgProofBatch.TotalOperands
import Proofs.KzgVerifyCellKzgProofBatch.X86SumOperands

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

abbrev Log := List Crypto.X86_64.Event
def target (c : Context) := CellRoutine.target call c.base
def cost := Crypto.Kzg.FrAdd.X86_64.program.length
def result (c : Context) (s : Cpu) :=
  Crypto.Kzg.FrAdd.X86_64.run (launch c s)

attribute [local irreducible] args located launch result

def AtLaunch (c : Context) (s : Cpu) (child : Crypto.Kzg.FrAdd.X86_64.Invocation (target c)) : Prop :=
  child.cpu = launch c s

structure Site (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  visit : Visit c l v p y u i s
  entered : ∃ child : Crypto.Kzg.FrAdd.X86_64.Invocation (target c), AtLaunch c s child ∧ child.authority = c.auth

noncomputable def Site.child (h : Site c l v p y u i s) := h.entered.choose
theorem Site.machine (h : Site c l v p y u i s) : h.child.cpu = launch c s := h.entered.choose_spec.1
theorem Site.authority (h : Site c l v p y u i s) : h.child.authority = c.auth := h.entered.choose_spec.2


structure Run (c : Context) (s : Cpu) (log : Log) : Prop where
  replay : Crypto.P256.ModAdd.X86_64.Replay FrAdd.x86Instructions (target c) c.auth (launch c s) Crypto.Kzg.FrAdd.X86_64.program log (result c s)
  length : log.length = cost

theorem Site.effect (h : Site c l v p y u i s) :
    Fft.X86_64.ChildReturn (launch c s) (result c s) ∧
    Fft.LeafResult FrAdd.referenceBytes (byteView (launch c s).mem) (byteView (result c s).mem)
      (Totals.cell l v h.visit.index).base (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.cell l v i).base
      (sumSlot u).base := by
  have ok := Fft.X86_64.Add.answer_correct h.child
  rw [h.machine] at ok
  obtain ⟨a,b,d,_⟩ := h.visit.fields
  rw [a,b,d] at ok
  unfold result
  exact ok

theorem Site.update (h : Site c l v p y u i s) {m : Arm64.Memory}
    (copy : BatchInverse.residue m (Totals.cell l v h.visit.index).base =
      BatchInverse.residue (byteView (result c s).mem) (sumSlot u).base)
    (frame : ∀ q, (Totals.area l v).Contains q → ¬(Totals.cell l v h.visit.index).Contains q →
      m.cells q = (byteView s.mem).cells q) :
    Totals.Stored l v p y (i+1) m :=
  h.visit.operands.update h.visit.fetch.bank.room h.visit.fetch.totals h.effect.2 copy frame

theorem Site.scratch (h : Site c l v p y u i s) :
    Unchanged (byteView s.mem) (byteView (result c s).mem) (l.scratch v) := by
  intro q hit
  exact (h.effect.2.stable q (fun bad => h.visit.space.2.2 q ⟨bad,hit⟩)).trans (h.visit.scratch q hit)

#print axioms Site.machine
#print axioms Site.effect
#print axioms Site.update
#print axioms Site.scratch
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
