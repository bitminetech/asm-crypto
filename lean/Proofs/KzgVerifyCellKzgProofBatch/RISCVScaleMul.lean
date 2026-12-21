import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleOperands

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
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
open EthLib.Cryptography.Bls (Fr)

open Crypto.Kzg.FrMul.RISCV64 (Invocation leftRegion rightRegion resultRegion stackRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] mulArgs mulEntry

def mulBase (c : Context) := CellRoutine.target (call .mul) c.base
def multiplied (c : Context) (s : CPU) := VerifyBlobKzgProofBatch.RISCV64.Multiply.out (mulEntry c s)

attribute [local irreducible] mulBase multiplied

structure MulSite (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : CPU) (i : Nat) (s : CPU) : Prop where
  factor : Factor c l v p y es u i s
  entered : ∃ child : Invocation (mulBase c), child.cpu = mulEntry c s

variable (h : MulSite c l v p y es u i s)
include h

noncomputable def MulSite.child (h : MulSite c l v p y es u i s) := h.entered.choose

theorem MulSite.machine : h.child.cpu = mulEntry c s := h.entered.choose_spec

theorem MulSite.paired (g : MulSite c l v p y es w i t) (same : stack u = stack w) :
    ∃ log, VerifyBlobKzgProofBatch.RISCV64.Multiply.Run h.child log ∧ VerifyBlobKzgProofBatch.RISCV64.Multiply.Run g.child log := by
  obtain ⟨a,b,d,stackA,linkA⟩ := h.factor.fields
  obtain ⟨a',b',d',stackB,linkB⟩ := g.factor.fields
  apply VerifyBlobKzgProofBatch.RISCV64.Multiply.pair
  all_goals rw [h.machine,g.machine]
  · rw [stackA,stackB,same]
  · exact a.trans a'.symm
  · exact b.trans b'.symm
  · exact d.trans d'.symm
  · exact linkA.trans linkB.symm

theorem MulSite.operands :
    residue h.child.cpu.mem (leftRegion h.child.cpu).base =
        encodeValue (y.powers[i]'(h.factor.tick.lt.trans_eq h.factor.tick.progress.source.batch.powers.symm)) ∧
    residue h.child.cpu.mem (rightRegion h.child.cpu).base =
        encodeValue ((y.shifts[i]'(h.factor.tick.lt.trans_eq h.factor.tick.progress.source.batch.shifts.symm)) ^ (Fr.ofNat 64)) ∧
    resultRegion h.child.cpu = Scaling.cell l v i := by
  have room := h.factor.tick.bank.room
  have pw := Powers.location room h.factor.tick.lt
  have tmp := (Accumulator.temporary_info room).1
  rw [h.machine,h.factor.regions.1,h.factor.regions.2.1,h.factor.regions.2.2]
  refine ⟨?_,?_,rfl⟩
  · exact (BatchInverse.scalar_same pw.1 rfl (fun q hit => h.factor.inputs q
      ((Columns.usable room.space.valid room.ready 5 (by decide)).inside q (pw.2.1 q hit)))).trans
        (h.factor.tick.progress.source.power i _)
  · exact (BatchInverse.scalar_same tmp.valid rfl
      (fun q hit => h.factor.inputs q (tmp.inside q hit))).trans h.factor.tick.value

theorem MulSite.written :
    residue (multiplied c s).mem (Scaling.cell l v i).base =
        encodeValue ((y.powers[i]'(h.factor.tick.lt.trans_eq h.factor.tick.progress.source.batch.powers.symm)) *
          ((y.shifts[i]'(h.factor.tick.lt.trans_eq h.factor.tick.progress.source.batch.shifts.symm)) ^ (Fr.ofNat 64))) ∧
    ∀ q, ¬(Scaling.cell l v i).Contains q → ¬(stackRegion (mulEntry c s)).Contains q →
      (multiplied c s).mem.cells q = (mulEntry c s).mem.cells q := by
  unfold multiplied
  obtain ⟨left,right,dest⟩ := h.operands
  have effect := BatchInverse.RISCV64.Multiply.effect h.child _ _ left right
  rw [dest,h.machine] at effect
  have frame := BatchInverse.RISCV64.Multiply.stack_effect h.child
  rw [h.machine] at frame
  exact ⟨effect.result,fun q away safe => (effect.frame q away).trans (frame q safe)⟩

theorem MulSite.returned {log : Events} (ran : VerifyBlobKzgProofBatch.RISCV64.Multiply.Run h.child log) :
    (multiplied c s).pc = c.base + 1102#64 ∧
    (multiplied c s).reg 2 = (stack u).body := by
  unfold multiplied
  have ret := ran.returned
  rw [h.machine] at ret
  refine ⟨ret.pc.trans h.factor.fields.2.2.2.2,?_⟩
  exact ret.stack.trans h.factor.fields.2.2.2.1

#print axioms MulSite.machine
#print axioms MulSite.paired
#print axioms MulSite.operands
#print axioms MulSite.written
#print axioms MulSite.returned
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
