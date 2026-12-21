import Proofs.KzgRecoverCellsAndKzgProofs.X86ReconstructionFlow
import Proofs.KzgRecoverCellsAndKzgProofs.ReturnedBytes
import Proofs.KzgComputeCells.X86Nested

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.X86_64 (Event Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {ctx : Context} {child : Extension ctx} {s t u w z : Cpu} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.Fk20.X86_64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.X86_64 (byteView)
open Crypto.Baseline (KeepsBorrowed)

structure Owned (ctx : Context) (l : Layout) (v : Input) (u : Cpu) : Prop where
  space : l.Space v (stack u)
  inputs : ∀ j q, (l.source j).Contains q → ctx.parent.shared q
  exclusive : ∀ q, ctx.parent.exclusive q ↔ (l.scratch v).Contains q ∨
    l.output.Contains q ∨ l.out.Contains q ∨ (stack u).full.Contains q
  separate : ∀ q, ctx.parent.shared q → ¬ctx.parent.exclusive q

structure Agree (ctx : Context) (s t : Cpu) : Prop where
  regs : t = {s with mem := t.mem}
  mem : KeepsBorrowed ctx.parent s.mem.read t.mem.read

theorem Agree.cell (h : Agree ctx s t) (a : Address) (ha : ctx.parent.protected a) :
    (byteView t.mem).cells a = (byteView s.mem).cells a := by
  simp only [byteView,Arm64.Memory.ofFn,h.mem a ha]

theorem Agree.restored (h : Agree ctx s t) (r : Blocks.Restored u s) : Blocks.Restored u t := by
  have reg : ∀ j, t.regs.get j = s.regs.get j := by intro j; rw [h.regs]
  exact ⟨(reg _).trans r.top,(congrArg Cpu.rip h.regs).trans r.ret,
    (congrArg Cpu.ms h.regs).trans r.live,fun j => (reg _).trans (r.saved j)⟩

theorem Agree.answer (h : Agree ctx s t) (a : Owned ctx l v u) (r : Finish.Answer l v s) :
    Finish.Answer l v t :=
  Published.transfer r a.space.valid
    (fun q hit => h.cell q (.inr ((a.exclusive q).mpr (.inr (.inl hit)))))
    (fun q hit => h.cell q (.inr ((a.exclusive q).mpr (.inr (.inr (.inl hit))))))

theorem Agree.reject (h : Agree ctx s t) (a : Owned ctx l v u) (r : Rows.Rejected l v u s) :
    Rows.Rejected l v u t := by
  have reg : ∀ j, t.regs.get j = s.regs.get j := by intro j; rw [h.regs]
  refine ⟨h.restored r.restore,?_,?_,?_,?_⟩
  · rw [reg]; exact r.ref
  · exact fun q hit => (h.cell q (.inr ((a.exclusive q).mpr (.inr (.inl hit))))).trans (r.cells q hit)
  · exact fun q hit => (h.cell q (.inr ((a.exclusive q).mpr (.inr (.inr (.inl hit)))))).trans (r.proofs q hit)
  · exact fun j q hit => (h.cell q (.inl (a.inputs j q hit))).trans (r.inputs j q hit)

theorem Agree.success (h : Agree ctx s t) (a : Owned ctx l v u) (r : Success.Result l v u s) :
    Success.Result l v u t := by
  have reg : ∀ j, t.regs.get j = s.regs.get j := by intro j; rw [h.regs]
  exact ⟨h.restored r.restore,(reg _).trans r.status,h.answer a r.answer,
    fun j q hit => (h.cell q (.inl (a.inputs j q hit))).trans (r.inputs j q hit)⟩

#print axioms Agree.cell
#print axioms Agree.restored
#print axioms Agree.answer
#print axioms Agree.reject
#print axioms Agree.success
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
