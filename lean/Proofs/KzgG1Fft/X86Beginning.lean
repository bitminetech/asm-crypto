import Proofs.KzgG1Fft.X86Admission

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


open Crypto.KzgBitReversal.X86_64 (NativeResult)
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.Kzg.Fft (div_word)
open Crypto.X86_64 (byteView)
variable {c : Context} {s t : Cpu}

structure StageEntry (c : Context) (s : Cpu) : Prop where
  ready : Ready c s
  intact : Intact c.req c.frame (view c.entry) (view s)
  saved : ∀ p, c.frame.savedArea.Contains p → (view s).cells p = (view (captured c)).cells p
  pc : s.rip = c.base + 38#64
  live : Live s
  stack : s.regs.get .rsp = c.frame.low
  vals : s.regs.get .rbx = c.req.vals
  size : s.regs.get .rbp = word c.req.n
  roots : s.regs.get .r12 = c.req.table
  rev : Reversed c.req.state (view c.entry) (view s) c.req.k

theorem Dispatched.resume (a : Dispatched c s) (r : ReversalImage c)
    (ready : Ready c t) (perm : ∀ p, (view t).perm p = (view s).perm p)
    (ans : NativeResult (a.invocation r) t) : StageEntry c t := by
  have l := a.ready.layout
  have eq := ans.entriesEq
  change Crypto.KzgBitReversal.entries (bits := c.req.k) (stride := 144)
    (s.regs.get .rdi) (view t).read8 = Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (s.regs.get .rdi) (view s).read8) at eq
  rw [a.state] at eq
  have rev : Reversed c.req.state (view s) (view t) c.req.k := eq
  have keep : ∀ p, ¬c.frame.callee.Contains p → ¬c.req.writable p →
      (view t).cells p = (view s).cells p := by
    intro p hf hx
    change ¬c.req.state.Contains p at hx
    rw [← a.arena_eq] at hx
    simpa [view,byteView,Arm64.Memory.ofFn,Dispatched.invocation] using ans.outside p (fun e => e.elim hx (fun z => hf (a.revScratch.inside p z)))
  have out : Intact c.req c.frame (view c.entry) (view t) :=
    ⟨fun p hf hx => (keep p (mt (l.child p) hf) hx).trans (a.away p hf),
      fun p => perm p⟩
  have save : ∀ p, c.frame.savedArea.Contains p → (view t).cells p = (view (captured c)).cells p := by
    intro p hp
    rw [a.opened.init.memory]
    exact (keep p (fun hc => l.good.isolated.2.2.2 p ⟨hc,hp⟩)
      (fun hw => l.apart p (.inr hw) (l.saved p hp))).trans (a.saved p hp)
  have sp : t.regs.get .rsp = c.frame.low := by
    change t.regs.get .rsp = _
    exact ans.abi.stack.trans ((congrArg (· + 8#64) a.stack).trans (BitVec.sub_add_cancel _ _))
  refine ⟨ready,out,save,ans.abi.link.trans a.ret,ans.abi.live,sp,?_,?_,?_,l.reversed a.away rev⟩
  · exact (ans.abi.saved 0).trans a.vals
  · exact (ans.abi.saved 1).trans a.size
  · exact (ans.abi.saved 2).trans a.roots


theorem StageEntry.beginning (h : StageEntry c s) :
    Mark c.req c.frame c.base (execute start s) (.phase (.guard 0 (c.req.n/2))) ∧
      (execute start s).mem = s.mem := by
  have small : c.req.n < 2^64 := by have := h.ready.layout.valid.fit;omega
  have half : s.regs.get .rbp >>> 1 = word (c.req.n / 2) := by rw [h.size,div_word small];rfl
  obtain ⟨live,mem,pc,sp,v,n,r,_,d,k⟩ := start_effect s h.live
  refine ⟨⟨⟨live,sp.trans h.stack,v.trans h.vals,n.trans half,r.trans h.roots,
    rfl⟩,?_,show StageRegs _ _ _ from ⟨d,k.trans half⟩⟩,mem⟩
  rw [pc,h.pc,BitVec.add_assoc]
  rfl

#print axioms Dispatched.resume
#print axioms StageEntry.beginning

end Crypto.Kzg.G1Fft.X86_64
