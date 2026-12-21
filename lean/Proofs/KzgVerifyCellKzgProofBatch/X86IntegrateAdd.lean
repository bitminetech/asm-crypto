import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateAddEntry

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

def addBase (c : Context) := CellRoutine.target (call c.adx .add) c.base
def addCost := Crypto.Kzg.FrAdd.X86_64.program.length
def added (c : Context) (s : Cpu) :=
  Crypto.Kzg.FrAdd.X86_64.run (addEntry c s)

attribute [local irreducible] total addEntry added addBase

def AtAdd (c : Context) (s : Cpu) (child : Crypto.Kzg.FrAdd.X86_64.Invocation (addBase c)) : Prop :=
  child.cpu = addEntry c s

structure AddSite (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i j : Nat) (sum coeff : Array Fr) (s : Cpu) : Prop where
  visit : Summand c l v p y es u i j sum coeff s
  entered : ∃ child : Crypto.Kzg.FrAdd.X86_64.Invocation (addBase c), AtAdd c s child ∧ child.authority = c.auth

noncomputable def AddSite.child (h : AddSite c l v p y es u i j sum coeff s) := h.entered.choose
theorem AddSite.machine (h : AddSite c l v p y es u i j sum coeff s) : h.child.cpu = addEntry c s := h.entered.choose_spec.1
theorem AddSite.authority (h : AddSite c l v p y es u i j sum coeff s) : h.child.authority = c.auth := h.entered.choose_spec.2


structure AddRun (c : Context) (s : Cpu) (log : Events) : Prop where
  replay : Crypto.P256.ModAdd.X86_64.Replay FrAdd.x86Instructions (addBase c) c.auth (addEntry c s) Crypto.Kzg.FrAdd.X86_64.program log (added c s)
  length : log.length = addCost

theorem AddSite.effect (h : AddSite c l v p y es u i j sum coeff s) :
    Fft.X86_64.ChildReturn (addEntry c s) (added c s) ∧
    Fft.LeafResult FrAdd.referenceBytes (byteView (addEntry c s).mem) (byteView (added c s).mem)
      (Accumulator.cell l v j).base (temp l v u).base
      (Sum.sumSlot u).base := by
  have ok := Fft.X86_64.Add.answer_correct h.child
  rw [h.machine] at ok
  obtain ⟨a,b,d,_⟩ := h.visit.fields
  rw [a,b,d] at ok
  unfold added
  exact ok

theorem AddSite.value (h : AddSite c l v p y es u i j sum coeff s) :
    BatchInverse.residue (byteView (added c s).mem) (Sum.sumSlot u).base =
      FrInverse.encodeValue ((sum[j]'(h.visit.term.lt.trans_eq h.visit.input.row.width.symm)) +
        (coeff[j]'(h.visit.term.lt.trans_eq h.visit.input.row.len.symm)) * h.visit.input.row.power) :=
  h.visit.input.add h.visit.term.lt h.visit.value h.effect.2

theorem AddSite.scratch (h : AddSite c l v p y es u i j sum coeff s) :
    Unchanged (byteView s.mem) (byteView (added c s).mem) (l.scratch v) := by
  intro q hit
  exact (h.effect.2.stable q (fun bad => h.visit.space.2.2 q ⟨bad,hit⟩)).trans (h.visit.scratch q hit)

theorem AddSite.data (h : AddSite c l v p y es u i j sum coeff s) :
    Accumulator.Work l v y es i j sum coeff (byteView (added c s).mem) :=
  h.visit.term.data.keep h.visit.term.bank.room h.scratch

#print axioms AddSite.machine
#print axioms AddSite.authority
#print axioms AddSite.effect
#print axioms AddSite.value
#print axioms AddSite.scratch
#print axioms AddSite.data
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
