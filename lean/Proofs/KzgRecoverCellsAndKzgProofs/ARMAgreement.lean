import Proofs.KzgRecoverCellsAndKzgProofs.ARMReconstructionFlow
import Proofs.KzgRecoverCellsAndKzgProofs.ReturnedBytes
import Proofs.KzgComputeCells.ARMNested

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {ctx : Context} {child : Extension ctx} {s t u w z : State} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.Fk20.ARM64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged)

structure Owned (ctx : Context) (l : Layout) (v : Input) (u : State) : Prop where
  space : l.Space v (stack u)
  inputs : ∀ j q, (l.source j).Contains q → ctx.parent.shared q
  exclusive : ∀ q, ctx.parent.exclusive q ↔ (l.scratch v).Contains q ∨
    l.output.Contains q ∨ l.out.Contains q ∨ (stack u).full.Contains q
  separate : ∀ q, ctx.parent.shared q → ¬ctx.parent.exclusive q

structure Agree (ctx : Context) (s t : State) : Prop where
  regs : CPUProjection s = CPUProjection t
  mem : SameCellsOn ctx.parent.protected s.mem t.mem

theorem Agree.cell (h : Agree ctx s t) (a : Address) (ha : ctx.parent.protected a) :
    t.mem.cells a = s.mem.cells a :=
  (h.mem a ha).symm

theorem Agree.restored (h : Agree ctx s t) (r : Blocks.Restored u s) : Blocks.Restored u t := by
  have reg (j : Arm64.Reg) : t.readReg64 j = s.readReg64 j := by
    simpa only [projection_read64] using (congrArg (fun cpu => cpu.readReg64 j) h.regs).symm
  exact ⟨(congrArg State.sp h.regs).symm.trans r.top,(congrArg State.pc h.regs).symm.trans r.ret,
    (congrArg State.status h.regs).symm.trans r.live,fun j => (reg _).trans (r.saved j)⟩

theorem Agree.answer (h : Agree ctx s t) (a : Owned ctx l v u) (r : Finish.Answer l v s) :
    Finish.Answer l v t :=
  Published.transfer r a.space.valid
    (fun q hit => h.cell q (.inr ((a.exclusive q).mpr (.inr (.inl hit)))))
    (fun q hit => h.cell q (.inr ((a.exclusive q).mpr (.inr (.inr (.inl hit))))))

theorem Agree.reject (h : Agree ctx s t) (a : Owned ctx l v u) (r : Rows.Rejected l v u s) :
    Rows.Rejected l v u t := by
  have reg (j : Arm64.Reg) : t.readReg64 j = s.readReg64 j := by
    simpa only [projection_read64] using (congrArg (fun cpu => cpu.readReg64 j) h.regs).symm
  refine ⟨h.restored r.restore,?_,?_,?_,?_⟩
  · rw [reg]; exact r.ref
  · exact fun q hit => (h.cell q (.inr ((a.exclusive q).mpr (.inr (.inl hit))))).trans (r.cells q hit)
  · exact fun q hit => (h.cell q (.inr ((a.exclusive q).mpr (.inr (.inr (.inl hit)))))).trans (r.proofs q hit)
  · exact fun j q hit => (h.cell q (.inl (a.inputs j q hit))).trans (r.inputs j q hit)

theorem Agree.success (h : Agree ctx s t) (a : Owned ctx l v u) (r : Success.Result l v u s) :
    Success.Result l v u t := by
  have reg (j : Arm64.Reg) : t.readReg64 j = s.readReg64 j := by
    simpa only [projection_read64] using (congrArg (fun cpu => cpu.readReg64 j) h.regs).symm
  exact ⟨h.restored r.restore,(reg _).trans r.status,h.answer a r.answer,
    fun j q hit => (h.cell q (.inl (a.inputs j q hit))).trans (r.inputs j q hit)⟩

#print axioms Agree.cell
#print axioms Agree.restored
#print axioms Agree.answer
#print axioms Agree.reject
#print axioms Agree.success
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
