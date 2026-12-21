import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearSite

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom request instructionBound)

open Crypto.Kzg.G1Lincomb.X86_64 (Live Link Installed)
open Combination (Call)

structure Resources (ctx : Context) (rom : Rom) (l : Linear) (r : Region) (n : Nat) (s : Cpu) where
  auth : Authority
  authority : Crypto.HMACSHA256.X86_64.ScopedAuthority ctx.parent auth
  held : G1Lincomb.X86_64.CodeHeld ctx.adx s.rip ctx.parent
  frame : ∀ q, r.Contains q → auth.writable q → (l.request r n).writable q
  confined : ∀ q, auth.writable q →
    (r.Contains q ∧ ¬(Crypto.HMACSHA256.regionSlice r 0 8).Contains q) ∨
      (Crypto.HMACSHA256.stackRegion (s.regs.get .rsp) 3688).Contains q
  ready : G1Lincomb.X86_64.Ready (⟨s,n,37160 + 32*n,ctx.adx,auth⟩ : G1Lincomb.X86_64.Context) (s)
  link : Link (⟨s,n,37160 + 32*n,ctx.adx,auth⟩ : G1Lincomb.X86_64.Context)
  code : Installed rom (⟨s,n,37160 + 32*n,ctx.adx,auth⟩ : G1Lincomb.X86_64.Context)

structure Site (ctx : Context) (rom : Rom) (l : Linear) (r : Region) (n : Nat) (s : Cpu) where
  start : Start ctx l r n s
  cpu : Cpu
  atCall : cpu = entry ctx l s
  resources : Resources ctx rom l r n cpu

variable {ctx : Context} {rom : Rom} {l : Linear} {r : Region} {n cap : Nat}
    {s t u : Cpu} {a : Batch} {body : Events}

theorem Site.state (h : Site ctx rom l r n s) :
    let t := h.cpu
    t.rip = target ctx l ∧ t.mem.readSize .q (PointArgs.sp t) = link ctx l ∧
    PointArgs.sp t = PointArgs.sp s - 8#64 ∧
    request t n (37160 + 32*n) = l.request r n ∧ Live t := by
  rw [h.atCall]
  obtain ⟨_,pos,ret,stk,args,live,_⟩ := h.start.enter
  exact ⟨pos,ret,stk,args,live⟩

def Site.child (h : Site ctx rom l r n s) : Call rom l r n h.cpu :=
  ⟨ctx.adx,h.resources.auth,h.state.2.2.2.1,h.resources.frame,h.resources.ready,
    h.state.2.2.2.2,h.resources.link,h.resources.code⟩

theorem Site.prepare (h : Site ctx rom l r n s) (ready : Ready r cap n) :
    Header r n (byteView h.cpu.mem) ∧ Frame l r n (byteView s.mem) (byteView h.cpu.mem) := by
  rw [h.atCall]
  exact h.start.prepare ready

structure Trace where
  args : Events
  body : Events

def Trace.steps (tr : Trace) := tr.args.length + tr.body.length

inductive Run (ctx : Context) (rom : Rom) (l : Linear) (r : Region) (n : Nat)
    (a : Batch) (s : Cpu) : Trace → Cpu → Prop where
  | mk {body u} (h : Site ctx rom l r n s) (inputs : Inputs l r n (byteView h.cpu.mem) a)
      (path : Combination.Run h.child a body u) : Run ctx rom l r n a s ⟨front ctx l s,body⟩ u

theorem Site.pair (h : Site ctx rom l r n s) (g : Site ctx rom l r n t) (ready : Ready r cap n)
    (stack : PointArgs.sp s = PointArgs.sp t)
    (left : Inputs l r n (byteView h.cpu.mem) a) (right : Inputs l r n (byteView g.cpu.mem) a) :
    ∃ trace u z, Run ctx rom l r n a s trace u ∧ Run ctx rom l r n a t trace z := by
  have head := h.start.trace g.start stack
  obtain ⟨p,ret,sp,_⟩ := h.state
  obtain ⟨q,ret',sp',_⟩ := g.state
  obtain ⟨body,u,z,one,two⟩ := h.child.pair g.child ready
    (sp.trans ((congrArg (· - 8#64) stack).trans sp'.symm)) (p.trans q.symm) rfl left right
  refine ⟨_,u,z,.mk h left one,?_⟩
  rw [head]
  exact .mk g right two

theorem Run.result {trace : Trace} (h : Run ctx rom l r n a s trace u) (ready : Ready r cap n) :
    Output l r (byteView u.mem) a ∧ Frame l r n (byteView s.mem) (byteView u.mem) ∧
    u.rip = link ctx l ∧ PointArgs.sp u = PointArgs.sp s ∧ trace.steps ≤ 20 + instructionBound n := by
  cases h with
  | mk site inputs path =>
    obtain ⟨_,ret,sp,_⟩ := site.state
    refine ⟨path.value,(site.prepare ready).2.trans path.frame,path.returned.pc.trans ret,?_,?_⟩
    · have eq : PointArgs.sp u = PointArgs.sp site.cpu + 8#64 := path.returned.stack
      rw [eq,sp];bv_omega
    · simp only [Trace.steps,front_length]
      exact Nat.add_le_add (by decide) path.bound

#print axioms Site.state
#print axioms Site.child
#print axioms Site.prepare
#print axioms Site.pair
#print axioms Run.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
