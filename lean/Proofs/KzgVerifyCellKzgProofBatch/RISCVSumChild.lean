import Proofs.KzgFft.RISCVReturned
import Proofs.KzgVerifyCellKzgProofBatch.TotalOperands
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumOperands

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

abbrev Log := List (List Access)
def target (c : Context) := CellRoutine.target call c.base
def cost := Crypto.Kzg.FrAdd.RISCV64.code.length
def result (c : Context) (s : CPU) :=
  Crypto.P256.ModAdd.RISCV64.execute Crypto.Kzg.FrAdd.RISCV64.code (launch c s)

attribute [local irreducible] args located launch result

def AtLaunch (c : Context) (s : CPU) (child : Crypto.Kzg.FrAdd.RISCV64.Invocation (target c)) : Prop :=
  child.cpu = launch c s

structure Site (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : CPU) (i : Nat) (s : CPU) : Prop where
  visit : Visit c l v p y u i s
  entered : ∃ child : Crypto.Kzg.FrAdd.RISCV64.Invocation (target c), AtLaunch c s child

noncomputable def Site.child (h : Site c l v p y u i s) := h.entered.choose
theorem Site.machine (h : Site c l v p y u i s) : h.child.cpu = launch c s := h.entered.choose_spec


structure Run (c : Context) (s : CPU) (log : Log) : Prop where
  replay : Crypto.P256.ModAdd.RISCV64.Linked.Replay FrAdd.riscvInstructions (target c) (launch c s) log (result c s)
  length : log.length = cost

private theorem answer_at {b x z r : Address} (j : Crypto.Kzg.FrAdd.RISCV64.Invocation b)
    (eq : j.cpu = s)
    (one : s.reg 10#5 = x) (two : s.reg 11#5 = z) (output : s.reg 12#5 = r) :
    Fft.RISCV64.ChildReturn s (Crypto.P256.ModAdd.RISCV64.execute Crypto.Kzg.FrAdd.RISCV64.code s) ∧
      Fft.LeafResult FrAdd.referenceBytes s.mem (Crypto.P256.ModAdd.RISCV64.execute Crypto.Kzg.FrAdd.RISCV64.code s).mem x z r := by
  subst s x z r
  exact Fft.RISCV64.Add.answer_correct j

theorem Site.effect (h : Site c l v p y u i s) :
    Fft.RISCV64.ChildReturn (launch c s) (result c s) ∧
    Fft.LeafResult FrAdd.referenceBytes (launch c s).mem (result c s).mem
      (Totals.cell l v h.visit.index).base (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.cell l v i).base
      (sumSlot u).base := by
  obtain ⟨a,b,d,_⟩ := h.visit.fields
  unfold result
  exact answer_at (s := launch c s) (r := (sumSlot u).base) h.child h.machine a b d

theorem Site.update (h : Site c l v p y u i s) {m : Arm64.Memory}
    (copy : BatchInverse.residue m (Totals.cell l v h.visit.index).base =
      BatchInverse.residue (result c s).mem (sumSlot u).base)
    (frame : ∀ q, (Totals.area l v).Contains q → ¬(Totals.cell l v h.visit.index).Contains q →
      m.cells q = s.mem.cells q) :
    Totals.Stored l v p y (i+1) m :=
  h.visit.operands.update h.visit.fetch.bank.room h.visit.fetch.totals h.effect.2 copy frame

theorem Site.scratch (h : Site c l v p y u i s) :
    Unchanged s.mem (result c s).mem (l.scratch v) := by
  intro q hit
  exact (h.effect.2.stable q (fun bad => h.visit.space.2.2 q ⟨bad,hit⟩)).trans (h.visit.scratch q hit)

#print axioms Site.machine
#print axioms Site.effect
#print axioms Site.update
#print axioms Site.scratch
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
