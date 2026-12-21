import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReconstructionFlow
import Proofs.KzgRecoverCellsAndKzgProofs.ReturnedBytes
import Proofs.KzgComputeCells.RISCVNested

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Ambient)
variable {ctx : Context} {child : Extension ctx} {s t u w z : CPU} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.Fk20.RISCV64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged)

structure Owned (ctx : Context) (l : Layout) (v : Input) (u : CPU) : Prop where
  space : l.Space v (stack u)
  inputs : ∀ j q, (l.source j).Contains q → ctx.parent.shared q
  exclusive : ∀ q, ctx.parent.exclusive q ↔ (l.scratch v).Contains q ∨
    l.output.Contains q ∨ l.out.Contains q ∨ (stack u).full.Contains q
  separate : ∀ q, ctx.parent.shared q → ¬ctx.parent.exclusive q

structure Agree (ctx : Context) (s t : CPU) : Prop where
  regs : s.regs = t.regs
  pc : s.pc = t.pc
  mem : ∀ a, ctx.parent.protected a → s.mem.cells a = t.mem.cells a

theorem Agree.cell (h : Agree ctx s t) (a : Address) (ha : ctx.parent.protected a) :
    t.mem.cells a = s.mem.cells a :=
  (h.mem a ha).symm

theorem Agree.restored (h : Agree ctx s t) (r : Blocks.Restored u s) : Blocks.Restored u t := by
  have reg (j : Crypto.RISCV64.Reg) : t.reg j = s.reg j := by simp only [CPU.reg,h.regs]
  exact ⟨(reg _).trans r.top,h.pc.symm.trans r.ret,fun j => (reg _).trans (r.saved j)⟩

theorem Agree.answer (h : Agree ctx s t) (a : Owned ctx l v u) (r : Finish.Answer l v s) :
    Finish.Answer l v t :=
  Published.transfer r a.space.valid
    (fun q hit => h.cell q (.inr ((a.exclusive q).mpr (.inr (.inl hit)))))
    (fun q hit => h.cell q (.inr ((a.exclusive q).mpr (.inr (.inr (.inl hit))))))

theorem Agree.reject (h : Agree ctx s t) (a : Owned ctx l v u) (r : Rows.Rejected l v u s) :
    Rows.Rejected l v u t := by
  have reg (j : Crypto.RISCV64.Reg) : t.reg j = s.reg j := by simp only [CPU.reg,h.regs]
  refine ⟨h.restored r.restore,?_,?_,?_,?_⟩
  · rw [reg]; exact r.ref
  · exact fun q hit => (h.cell q (.inr ((a.exclusive q).mpr (.inr (.inl hit))))).trans (r.cells q hit)
  · exact fun q hit => (h.cell q (.inr ((a.exclusive q).mpr (.inr (.inr (.inl hit)))))).trans (r.proofs q hit)
  · exact fun j q hit => (h.cell q (.inl (a.inputs j q hit))).trans (r.inputs j q hit)

theorem Agree.success (h : Agree ctx s t) (a : Owned ctx l v u) (r : Success.Result l v u s) :
    Success.Result l v u t := by
  have reg (j : Crypto.RISCV64.Reg) : t.reg j = s.reg j := by simp only [CPU.reg,h.regs]
  exact ⟨h.restored r.restore,(reg _).trans r.status,h.answer a r.answer,
    fun j q hit => (h.cell q (.inl (a.inputs j q hit))).trans (r.inputs j q hit)⟩

#print axioms Agree.cell
#print axioms Agree.restored
#print axioms Agree.answer
#print axioms Agree.reject
#print axioms Agree.success
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
