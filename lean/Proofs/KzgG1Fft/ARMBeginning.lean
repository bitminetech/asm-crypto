import Proofs.KzgG1Fft.ARMAdmission

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Crypto.KzgBitReversal.ARM64 (NativeResult)
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.Kzg.Fft (div_word)

variable {c : Context} {s t : State}

structure StageEntry (c : Context) (s : State) : Prop where
  ready : Ready c s
  intact : Intact c.req c.frame (view c.entry) (view s)
  saved : ∀ p, c.frame.savedArea.Contains p → (view s).cells p = (view (captured c)).cells p
  pc : s.pc = c.base + 56#64
  live : Live s
  stack : s.sp = c.frame.low
  vals : s.readReg64 .x19 = c.req.vals
  size : s.readReg64 .x20 = word c.req.n
  roots : s.readReg64 .x21 = c.req.table
  space : s.readReg64 .x22 = c.frame.low
  rev : Reversed c.req.state (view c.entry) (view s) c.req.k

theorem Dispatched.resume (a : Dispatched c s) (r : ReversalImage c)
    (ready : Ready c t) (perm : ∀ p, (view t).perm p = (view s).perm p)
    (ans : NativeResult (a.invocation r) t) : StageEntry c t := by
  have l := a.ready.layout
  have eq := ans.entriesEq
  change Crypto.KzgBitReversal.entries (bits := c.req.k) (stride := 144)
    (s.readReg64 .x0) (view t).read8 = Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (s.readReg64 .x0) (view s).read8) at eq
  rw [a.state] at eq
  have rev : Reversed c.req.state (view s) (view t) c.req.k := eq
  have keep : ∀ p, ¬c.frame.callee.Contains p → ¬c.req.writable p →
      (view t).cells p = (view s).cells p := by
    intro p hf hx
    change ¬c.req.state.Contains p at hx
    rw [← a.arena_eq] at hx
    exact ans.outside p hx
  have out : Intact c.req c.frame (view c.entry) (view t) :=
    ⟨fun p hf hx => (keep p (mt (l.child p) hf) hx).trans (a.away p hf),
      fun p => (perm p).trans (a.path.keeps_permissions p)⟩
  have save : ∀ p, c.frame.savedArea.Contains p → (view t).cells p = (view (captured c)).cells p := by
    intro p hp
    rw [a.opened.init.memory]
    exact (keep p (fun hc => l.good.isolated.2.2.2 p ⟨hc,hp⟩)
      (fun hw => l.apart p (.inr hw) (l.saved p hp))).trans (a.saved p hp)
  refine ⟨ready,out,save,ans.returns.trans a.ret,ans.live,ans.stack.trans a.stack,?_,?_,?_,?_,l.reversed a.away rev⟩
  · exact (ans.abi.regs 19#5 (by decide +kernel)).trans a.vals
  · exact (ans.abi.regs 20#5 (by decide +kernel)).trans a.size
  · exact (ans.abi.regs 21#5 (by decide +kernel)).trans a.roots
  · exact (ans.abi.regs 22#5 (by decide +kernel)).trans a.space


theorem StageEntry.beginning (h : StageEntry c s) :
    Mark c.req c.frame c.base (runDecoded start s) (.phase (.guard 0 (c.req.n/2))) ∧
      (runDecoded start s).mem = s.mem := by
  have small : c.req.n < 2^64 := by have := h.ready.layout.valid.fit;omega
  have half : s.readReg64 .x20 >>> 1 = word (c.req.n / 2) := by rw [h.size,div_word small];rfl
  obtain ⟨live,sp,mem,pc,v,n,r,a,d,k,_⟩ := start_effect s
  refine ⟨⟨⟨live.trans h.live,sp.trans h.stack,v.trans h.vals,n.trans h.size,r.trans h.roots,
    a.trans h.space⟩,?_,show StageRegs _ _ _ from ⟨d,k.trans half⟩⟩,mem⟩
  rw [pc,h.pc,BitVec.add_assoc]
  rfl

#print axioms Dispatched.resume
#print axioms StageEntry.beginning

end Crypto.Kzg.G1Fft.ARM64
