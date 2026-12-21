import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateSummand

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

variable (h : Summand c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] total

theorem Summand.fields :
    (addEntry c s).reg 10 = (Accumulator.cell l v j).base ∧
    (addEntry c s).reg 11 = (temp l v u).base ∧
    (addEntry c s).reg 12 = (Sum.sumSlot u).base ∧
    (addEntry c s).reg 2 = (stack u).body ∧
    (addEntry c s).reg 1 = CellRoutine.link 4 (call .add) c.base := by
  obtain ⟨keep,_,_,a,b,d,_⟩ := h.ready
  have fields (z : CPU) :
      let q := Calls.entered (call .add) c.base z
      q.reg 10 = z.reg 10 ∧ q.reg 11 = z.reg 11 ∧ q.reg 12 = z.reg 12 ∧
      q.reg 2 = z.reg 2 ∧ q.reg 1 = CellRoutine.link 4 (call .add) c.base := by
    simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]
  obtain ⟨aa,bb,dd,stack,link⟩ := fields (total s)
  exact ⟨aa.trans a,bb.trans b,dd.trans d,stack.trans (keep.1.trans h.term.bank.sp),link⟩


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

theorem Summand.space :
    (Sum.sumSlot u).Valid ∧ Crypto.BlsMillerLoop.Within (Sum.sumSlot u) (stack u).full ∧
    (Sum.sumSlot u).Disjoint (l.scratch v) := by
  have space := h.term.bank.room.space
  have valid := Stack.local_valid space.room
  have fit : 112 + 32 ≤ (stack u).localFrame.bytes := by change _ ≤ 288; decide
  have inside : Crypto.BlsMillerLoop.Within (Sum.sumSlot u) (stack u).full :=
    fun q hit => Stack.local_in space.room q (regionSlice_inside _ _ _ valid fit q hit)
  exact ⟨regionSlice_valid _ _ _ valid fit,inside,fun q hit => space.scratch q ⟨inside q hit.1,hit.2⟩⟩

theorem Summand.altered :
    (addEntry c s).mem = s.mem := by
  have mem (b : CellRoutine.Call) (z : CPU) : (Calls.entered b c.base z).mem = z.mem := by
    simp (config := {decide := true}) [Calls.entered,CPU.put]
  unfold addEntry launch
  rw [mem,h.ready.2.1]

attribute [local irreducible] addEntry

theorem Summand.scratch : Unchanged s.mem (addEntry c s).mem (l.scratch v) := by
  rw [h.altered]; exact fun _ _ => rfl

theorem Summand.input :
    Accumulator.Work l v y es i j sum coeff (addEntry c s).mem :=
  h.term.data.keep h.term.bank.room h.scratch

theorem Summand.value :
    BatchInverse.residue (addEntry c s).mem (temp l v u).base =
      FrInverse.encodeValue ((coeff[j]'(h.term.lt.trans_eq h.input.row.len.symm)) * h.input.row.power) := by
  exact (congrArg (fun m => BatchInverse.residue m (temp l v u).base) h.altered).trans h.term.value

#print axioms Summand.fields
#print axioms Summand.space
#print axioms Summand.altered
#print axioms Summand.scratch
#print axioms Summand.input
#print axioms Summand.value
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
