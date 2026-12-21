import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateAddEntry

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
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
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

def addBase (c : Context) := CellRoutine.target (call .add) c.base
def addCost := Crypto.Kzg.FrAdd.RISCV64.code.length
def added (c : Context) (s : CPU) :=
  Crypto.P256.ModAdd.RISCV64.execute Crypto.Kzg.FrAdd.RISCV64.code (addEntry c s)

attribute [local irreducible] total addEntry added addBase

def AtAdd (c : Context) (s : CPU) (child : Crypto.Kzg.FrAdd.RISCV64.Invocation (addBase c)) : Prop :=
  child.cpu = addEntry c s

structure AddSite (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : CPU) (i j : Nat) (sum coeff : Array Fr) (s : CPU) : Prop where
  visit : Summand c l v p y es u i j sum coeff s
  entered : ∃ child : Crypto.Kzg.FrAdd.RISCV64.Invocation (addBase c), AtAdd c s child

noncomputable def AddSite.child (h : AddSite c l v p y es u i j sum coeff s) := h.entered.choose
theorem AddSite.machine (h : AddSite c l v p y es u i j sum coeff s) : h.child.cpu = addEntry c s := h.entered.choose_spec


structure AddRun (c : Context) (s : CPU) (log : Events) : Prop where
  replay : Crypto.P256.ModAdd.RISCV64.Linked.Replay FrAdd.riscvInstructions (addBase c) (addEntry c s) log (added c s)
  length : log.length = addCost

private theorem answer_at {b x z r : Address} (j : Crypto.Kzg.FrAdd.RISCV64.Invocation b)
    (eq : j.cpu = s)
    (one : s.reg 10#5 = x) (two : s.reg 11#5 = z) (output : s.reg 12#5 = r) :
    Fft.RISCV64.ChildReturn s (Crypto.P256.ModAdd.RISCV64.execute Crypto.Kzg.FrAdd.RISCV64.code s) ∧
      Fft.LeafResult FrAdd.referenceBytes s.mem (Crypto.P256.ModAdd.RISCV64.execute Crypto.Kzg.FrAdd.RISCV64.code s).mem x z r := by
  subst s x z r
  exact Fft.RISCV64.Add.answer_correct j

theorem AddSite.effect (h : AddSite c l v p y es u i j sum coeff s) :
    Fft.RISCV64.ChildReturn (addEntry c s) (added c s) ∧
    Fft.LeafResult FrAdd.referenceBytes (addEntry c s).mem (added c s).mem
      (Accumulator.cell l v j).base (temp l v u).base
      (Sum.sumSlot u).base := by
  obtain ⟨a,b,d,_⟩ := h.visit.fields
  unfold added
  exact answer_at (s := addEntry c s) (r := (Sum.sumSlot u).base) h.child h.machine a b d

theorem AddSite.value (h : AddSite c l v p y es u i j sum coeff s) :
    BatchInverse.residue (added c s).mem (Sum.sumSlot u).base =
      FrInverse.encodeValue ((sum[j]'(h.visit.term.lt.trans_eq h.visit.input.row.width.symm)) +
        (coeff[j]'(h.visit.term.lt.trans_eq h.visit.input.row.len.symm)) * h.visit.input.row.power) :=
  h.visit.input.add h.visit.term.lt h.visit.value h.effect.2

theorem AddSite.scratch (h : AddSite c l v p y es u i j sum coeff s) :
    Unchanged s.mem (added c s).mem (l.scratch v) := by
  intro q hit
  exact (h.effect.2.stable q (fun bad => h.visit.space.2.2 q ⟨bad,hit⟩)).trans (h.visit.scratch q hit)

theorem AddSite.data (h : AddSite c l v p y es u i j sum coeff s) :
    Accumulator.Work l v y es i j sum coeff (added c s).mem :=
  h.visit.term.data.keep h.visit.term.bank.room h.scratch

#print axioms AddSite.machine
#print axioms AddSite.effect
#print axioms AddSite.value
#print axioms AddSite.scratch
#print axioms AddSite.data
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
