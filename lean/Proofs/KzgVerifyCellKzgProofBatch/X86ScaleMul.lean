import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleOperands

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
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

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion scratchRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] mulArgs mulEntry

def mulBase (c : Context) := CellRoutine.target (call c.adx .mul) c.base
def multiplied (c : Context) (s : Cpu) := VerifyBlobKzgProofBatch.X86_64.Multiply.out (mulEntry c s)

attribute [local irreducible] mulBase multiplied

structure MulSite (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  factor : Factor c l v p y es u i s
  entered : ∃ child : Invocation (mulBase c), child.cpu = mulEntry c s ∧ child.authority = c.auth

variable (h : MulSite c l v p y es u i s)
include h

noncomputable def MulSite.child (h : MulSite c l v p y es u i s) := h.entered.choose

theorem MulSite.machine : h.child.cpu = mulEntry c s := h.entered.choose_spec.1
theorem MulSite.authority : h.child.authority = c.auth := h.entered.choose_spec.2
#print axioms MulSite.authority

theorem MulSite.paired (g : MulSite c l v p y es w i t) (same : stack u = stack w) :
    ∃ log, VerifyBlobKzgProofBatch.X86_64.Multiply.Run h.child log ∧ VerifyBlobKzgProofBatch.X86_64.Multiply.Run g.child log := by
  obtain ⟨a,b,d,stackA,linkA⟩ := h.factor.fields
  obtain ⟨a',b',d',stackB,linkB⟩ := g.factor.fields
  apply VerifyBlobKzgProofBatch.X86_64.Multiply.pair
  all_goals rw [h.machine,g.machine]
  · rw [stackA,stackB,same]
  · exact a.trans a'.symm
  · exact b.trans b'.symm
  · exact d.trans d'.symm

theorem MulSite.operands :
    residue (byteView h.child.cpu.mem) (leftRegion h.child.cpu).base =
        encodeValue (y.powers[i]'(h.factor.tick.lt.trans_eq h.factor.tick.progress.source.batch.powers.symm)) ∧
    residue (byteView h.child.cpu.mem) (rightRegion h.child.cpu).base =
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
    residue (byteView (multiplied c s).mem) (Scaling.cell l v i).base =
        encodeValue ((y.powers[i]'(h.factor.tick.lt.trans_eq h.factor.tick.progress.source.batch.powers.symm)) *
          ((y.shifts[i]'(h.factor.tick.lt.trans_eq h.factor.tick.progress.source.batch.shifts.symm)) ^ (Fr.ofNat 64))) ∧
    ∀ q, ¬(Scaling.cell l v i).Contains q → ¬(scratchRegion (mulEntry c s)).Contains q →
      (byteView (multiplied c s).mem).cells q = (byteView (mulEntry c s).mem).cells q := by
  unfold multiplied
  obtain ⟨left,right,dest⟩ := h.operands
  have effect := BatchInverse.X86_64.Multiply.effect h.child _ _ left right
  rw [dest,h.machine] at effect
  have frame := BatchInverse.X86_64.Multiply.stack_effect h.child
  rw [h.machine] at frame
  exact ⟨effect.result,fun q away safe => (effect.frame q away).trans (frame q safe)⟩

theorem MulSite.returned {log : Events} (ran : VerifyBlobKzgProofBatch.X86_64.Multiply.Run h.child log) :
    (multiplied c s).rip = c.base + 1751#64 ∧
    (multiplied c s).regs.get .rsp = (stack u).body := by
  unfold multiplied
  have ret := ran.returned
  rw [h.machine] at ret
  refine ⟨ret.pc.trans h.factor.fields.2.2.2.2,?_⟩
  rw [ret.stack,h.factor.fields.2.2.2.1,BitVec.sub_add_cancel]

#print axioms MulSite.machine
#print axioms MulSite.paired
#print axioms MulSite.operands
#print axioms MulSite.written
#print axioms MulSite.returned
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
