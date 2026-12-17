import Proofs.KzgG1Fft.RISCVAdmission

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


open Crypto.KzgBitReversal.RISCV64 (NativeResult)
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.Kzg.Fft (div_word)

variable {c : Context} {s t : CPU}

structure StageEntry (c : Context) (s : CPU) : Prop where
  ready : Ready c s
  intact : Intact c.req c.frame (view c.entry) (view s)
  saved : ∀ p, c.frame.savedArea.Contains p → (view s).cells p = (view (captured c)).cells p
  pc : s.pc = c.base + 48#64
  live : Live s
  stack : s.reg 2#5 = c.frame.low
  vals : s.reg 9#5 = c.req.vals
  size : s.reg 18#5 = word c.req.n
  roots : s.reg 19#5 = c.req.table
  rev : Reversed c.req.state (view c.entry) (view s) c.req.k

theorem Dispatched.resume (a : Dispatched c s) (r : ReversalImage c)
    (ready : Ready c t) (perm : ∀ p, (view t).perm p = (view s).perm p)
    (ans : NativeResult (a.invocation r) t) : StageEntry c t := by
  have l := a.ready.layout
  have eq := ans.entriesEq
  change Crypto.KzgBitReversal.entries (bits := c.req.k) (stride := 144)
    (s.reg 10#5) (view t).read8 = Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (s.reg 10#5) (view s).read8) at eq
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
  refine ⟨ready,out,save,ans.returns.trans a.ret,True.intro,(ans.saved 2#5 (by decide +kernel)).trans a.stack,?_,?_,?_,l.reversed a.away rev⟩
  · exact (ans.saved 9#5 (by decide +kernel)).trans a.vals
  · exact (ans.saved 18#5 (by decide +kernel)).trans a.size
  · exact (ans.saved 19#5 (by decide +kernel)).trans a.roots


theorem StageEntry.beginning (h : StageEntry c s) :
    Mark c.req c.frame c.base (execute start s) (.phase (.guard 0 (c.req.n/2))) ∧
      (execute start s).mem = s.mem := by
  have small : c.req.n < 2^64 := by have := h.ready.layout.valid.fit;omega
  have half : s.reg 18#5 >>> 1 = word (c.req.n / 2) := by rw [h.size,div_word small];rfl
  obtain ⟨mem,pc,sp,_,v,n,r,_,d,k,_⟩ := start_effect s
  refine ⟨⟨⟨True.intro,sp.trans h.stack,v.trans h.vals,n.trans h.size,r.trans h.roots,
    rfl⟩,?_,show StageRegs _ _ _ from ⟨d,k.trans half⟩⟩,mem⟩
  rw [pc,h.pc,BitVec.add_assoc]
  rfl

#print axioms Dispatched.resume
#print axioms StageEntry.beginning

end Crypto.Kzg.G1Fft.RISCV64
