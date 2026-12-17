import Proofs.KzgG1Fft.X86Joint
import Proofs.KzgG1Fft.Prelude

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

open Crypto.Kzg.BatchInverse (Outside write_of_perm exec_of_perm)
open Crypto.X86_64 (Event)

variable {c : Context} {s t : Cpu}

def reversalBase (adx : Bool) (base : Address) := base + BitVec.ofInt 64 (reversalDelta adx)

abbrev Fixed (c : Context) := Immutable c.req c.frame

theorem Ready.next {es : Events} (h : Ready c s) (path : c.Path s es t) : Ready c t := by
  exact ⟨h.layout,path.keeps_code ⟨h.rights.code,h.rights.separate⟩ h.code,h.rights,h.read,h.write⟩

structure Opened (c : Context) : Prop where
  init : Initialized c (captured c)
  path : c.Path c.entry (entryEvents c) (captured c)
  away : Outside c.frame.area (view c.entry) (view (captured c))
  inputs : c.req.Inputs (view c.entry)
  entry : Ready c c.entry

theorem Joint.opened (j : Joint) (b : Bool) : Opened (j.ctx b) := by
  obtain ⟨p,i,h⟩ := (j.ready b).reserve (j.alive b)
  exact ⟨i,p,h,j.inputs b,j.ready b⟩

structure CanonicalCalls (c : Context) : Prop where
  target : ∀ k, canonical (receiver c.adx c.base k) = true
  resume : ∀ k, canonical (link c.base k) = true
  reversal : canonical (reversalBase c.adx c.base) = true

open Crypto.BlsG1Mul.Standard.X86_64 (called callAt)
def reverseJump (c : Context) (s : Cpu) := called c.base 33 (reversalDelta c.adx) s
def reverseEvents (c : Context) (s : Cpu) : List Event :=
  [(s.rip,callAt 33 (reversalDelta c.adx),[⟨true,s.regs.get .rsp - 8#64,8⟩])]

def atReversal (c : Context) := reverseJump c (captured c)
def prefixEvents (c : Context) := entryEvents c ++ reverseEvents c (captured c)

structure Dispatched (c : Context) (s : Cpu) : Prop where
  opened : Opened c
  path : c.Path c.entry (prefixEvents c) s
  ready : Ready c s
  saved : Saved c.entry s
  away : Outside c.frame.area (view c.entry) (view s)
  pc : s.rip = reversalBase c.adx c.base
  stack : s.regs.get .rsp = c.frame.low - 8#64
  ret : s.mem.readSize .q (s.regs.get .rsp) = c.base + 38#64
  live : Live s
  vals : s.regs.get .rbx = c.req.vals
  size : s.regs.get .rbp = BitVec.ofNat 64 c.req.n
  roots : s.regs.get .r12 = c.req.table
  state : s.regs.get .rdi = c.req.vals
  count : s.regs.get .rsi = c.req.count
  stride : s.regs.get .rdx = strideAt c

theorem jump_result (c : Context) (u : Cpu) (pc : u.rip = c.base + 33#64) :
    let t := reverseJump c u

    t.rip = reversalBase c.adx c.base ∧ t.regs.get .rsp = u.regs.get .rsp - 8#64 ∧
    t.mem = u.mem.writeSize .q (u.regs.get .rsp - 8#64) (c.base + 38#64) ∧ t.ms = u.ms ∧
    ∀ i, i ≠ .rsp → t.regs.get i = u.regs.get i := by
  simp (config := {decide := true}) [reverseJump,called,reversalBase,Regs.get_set_same]
  intro i hi
  exact Regs.get_set_ne _ _ _ _ (Ne.symm hi)

theorem Opened.dispatch (a : Opened c) (targets : CanonicalCalls c) : Dispatched c (atReversal c) := by
  have r := a.entry.next a.path
  have i := a.init
  have size := i.size.trans ((r.layout.length_same a.entry.outside).trans a.inputs.size)
  obtain ⟨pc,sp,mem,live,regs⟩ := jump_result c _ i.pc
  have path : c.Path (captured c) (reverseEvents c (captured c)) (atReversal c) := by
    refine child_call_replay (captured c) 33 (reversalDelta c.adx) i.pc i.live targets.reversal
      r.code r.rights (fragments c.adx).reversalCallOK ?_ (by decide) ?_
    · cases c.adx <;> decide +kernel
    · rw [i.stack]
      rintro _ ⟨j,hj,rfl⟩
      have z := BatchInverse.Scratch.link r.layout.good (by change 8 ≤ 1888;decide)
      exact r.write _ (.inr (z.area r.layout.good _
        (Crypto.ARM64.Imported.caller_region_contains_offset _ z.valid j hj)))
  have store : Outside c.frame.callee (view (captured c)) (view (atReversal c)) := by
    have z := BatchInverse.Scratch.link r.layout.good (by change 8 ≤ 1888;decide)
    intro p hp
    unfold view atReversal
    rw [mem,i.stack,Crypto.X86_64.byteView_write64]
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (Crypto.ARM64.Imported.caller_outside_delta _ z.valid p (fun hit => hp (z.inside p hit)))
  have sep := r.layout.good.isolated
  have save : Saved c.entry (atReversal c) := by
    intro p hp
    have e := store p (fun hit => sep.2.2.2 p ⟨hit,hp⟩)
    rw [i.memory] at e
    exact e
  have out := a.away.trans (store.widen sep.1)
  have ret : (atReversal c).mem.readSize .q ((atReversal c).regs.get .rsp) = c.base + 38#64 := by
    unfold atReversal
    rw [mem,sp,Crypto.X86_64.read64_write64]
  exact ⟨a,a.path.append path,r.next path,save,out,pc,sp.trans (congrArg (· - 8#64) i.stack),ret,live.trans i.live,
    (regs .rbx (by decide)).trans i.vals,
    (regs .rbp (by decide)).trans size,
    (regs .r12 (by decide)).trans i.roots,
    (regs .rdi (by decide)).trans i.state,
    (regs .rsi (by decide)).trans i.count,
    (regs .rdx (by decide)).trans i.stride⟩

theorem prefix_public {d : Context} (same : Public c d) (h : Ready c c.entry) (k : Ready d d.entry)
    (lc : Live c.entry) (ld : Live d.entry) (a : Opened c) (b : Opened d) :
    prefixEvents c = prefixEvents d ∧ (prefixEvents c).length ≤ 25 := by
  obtain ⟨eq,cost⟩ := entry_public same h k lc ld
  have pc : (captured c).rip = (captured d).rip := by rw [a.init.pc,b.init.pc,same.base]
  have sp : (captured c).regs.get .rsp = (captured d).regs.get .rsp := by rw [a.init.stack,b.init.stack,same.stack]
  rw [prefixEvents,prefixEvents,List.length_append]
  constructor
  · rw [eq]
    rw [reverseEvents,reverseEvents,pc,sp,same.adx]
  · exact Nat.add_le_add_right cost 1


#print axioms Opened.dispatch
#print axioms prefix_public

end Crypto.Kzg.G1Fft.X86_64
