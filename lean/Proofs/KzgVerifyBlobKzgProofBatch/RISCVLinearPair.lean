import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearSite
import Proofs.KzgG1Lincomb.RISCVSailTransfer

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom request instructionBound)

open Crypto.Kzg.G1Lincomb.RISCV64 (Live Link Installed)
open Combination (Call)

structure Resources (ctx : Context) (rom : Rom) (l : Linear) (r : Region) (n : Nat) (s : CPU) where
  rights : BorrowScope
  loaded : Crypto.RISCV64.Linked.Loaded (G1Lincomb.RISCV64.images s) s.mem
  placed : ∀ i : G1Lincomb.RISCV64.Piece, ChunkCodePlacement
    ((G1Lincomb.RISCV64.images s).bytes i) ((G1Lincomb.RISCV64.images s).address i) s.mem
  held : ∀ q, G1Lincomb.RISCV64.codeBytes s q → ctx.parent.protected q
  frame : ∀ q, r.Contains q → rights.exclusive q → (l.request r n).writable q
  confined : ∀ q, rights.exclusive q →
    (r.Contains q ∧ ¬(Crypto.HMACSHA256.regionSlice r 0 8).Contains q) ∨
      (Crypto.HMACSHA256.stackRegion (s.reg 2) 3904).Contains q
  ready : G1Lincomb.RISCV64.Ready (⟨Crypto.BlsFp6Mul.RISCV64.view rights s,n,37160 + 32*n⟩ : G1Lincomb.RISCV64.Context) (Crypto.BlsFp6Mul.RISCV64.view rights s)
  link : Link (⟨Crypto.BlsFp6Mul.RISCV64.view rights s,n,37160 + 32*n⟩ : G1Lincomb.RISCV64.Context)
  code : Installed rom (⟨Crypto.BlsFp6Mul.RISCV64.view rights s,n,37160 + 32*n⟩ : G1Lincomb.RISCV64.Context)

structure Site (ctx : Context) (rom : Rom) (l : Linear) (r : Region) (n : Nat) (s : CPU) where
  start : Start ctx l r n s
  cpu : CPU
  atCall : cpu = entry ctx l s
  resources : Resources ctx rom l r n cpu

variable {ctx : Context} {rom : Rom} {l : Linear} {r : Region} {n cap : Nat}
    {s t u : CPU} {a : Batch} {body : Events}

theorem Site.state (h : Site ctx rom l r n s) :
    let t := h.cpu
    t.pc = target ctx l ∧ t.reg 1 = link ctx l ∧
    t.reg 2 = s.reg 2 ∧
    request t n (37160 + 32*n) = l.request r n ∧ Live t := by
  rw [h.atCall]
  obtain ⟨_,pos,ret,stk,args,live,_⟩ := h.start.enter
  exact ⟨pos,ret,stk,args,live⟩

def Site.child (h : Site ctx rom l r n s) : Call rom l r n h.cpu :=
  ⟨h.resources.rights,h.state.2.2.2.1,h.resources.frame,h.resources.ready,
    h.state.2.2.2.2,h.resources.link,h.resources.code⟩

theorem Site.prepare (h : Site ctx rom l r n s) (ready : Ready r cap n) :
    Header r n h.cpu.mem ∧ Frame l r n s.mem h.cpu.mem := by
  rw [h.atCall]
  exact h.start.prepare ready

structure Trace where
  args : Events
  body : Events

def Trace.steps (tr : Trace) := tr.args.length + tr.body.length

inductive Run (ctx : Context) (rom : Rom) (l : Linear) (r : Region) (n : Nat)
    (a : Batch) (s : CPU) : Trace → CPU → Prop where
  | mk {body u} (h : Site ctx rom l r n s) (inputs : Inputs l r n h.cpu.mem a)
      (path : Combination.Run h.child a body u) : Run ctx rom l r n a s ⟨front ctx l s,body⟩ u

theorem Site.pair (h : Site ctx rom l r n s) (g : Site ctx rom l r n t) (ready : Ready r cap n)
    (stack : s.reg 2 = t.reg 2)
    (left : Inputs l r n h.cpu.mem a) (right : Inputs l r n g.cpu.mem a) :
    ∃ trace u z, Run ctx rom l r n a s trace u ∧ Run ctx rom l r n a t trace z := by
  have head := h.start.trace g.start stack
  obtain ⟨p,ret,sp,_⟩ := h.state
  obtain ⟨q,ret',sp',_⟩ := g.state
  obtain ⟨body,u,z,one,two⟩ := h.child.pair g.child ready
    (sp.trans (stack.trans sp'.symm)) (p.trans q.symm) left right
  refine ⟨_,u,z,.mk h left one,?_⟩
  rw [head]
  exact .mk g right two

theorem Run.result {trace : Trace} (h : Run ctx rom l r n a s trace u) (ready : Ready r cap n) :
    Output l r u.mem a ∧ Frame l r n s.mem u.mem ∧
    u.pc = link ctx l ∧ u.reg 2 = s.reg 2 ∧ trace.steps ≤ 20 + instructionBound n := by
  cases h with
  | mk site inputs path =>
    obtain ⟨_,ret,sp,_⟩ := site.state
    refine ⟨path.value,(site.prepare ready).2.trans path.frame,path.returned.pc.trans ret,?_,?_⟩
    · exact path.returned.stack.trans sp
    · simp only [Trace.steps,front_length]
      exact Nat.add_le_add (by decide) path.bound

#print axioms Site.state
#print axioms Site.child
#print axioms Site.prepare
#print axioms Site.pair
#print axioms Run.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
