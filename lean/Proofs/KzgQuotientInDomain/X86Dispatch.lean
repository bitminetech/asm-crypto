import Proofs.KzgQuotientInDomain.X86Index
import Proofs.KzgQuotientInDomain.X86EntryTrace

namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)


open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.X86_64 (called)

variable {c d : Context} {s t u v : Cpu}

abbrev Context.domain (c : Context) := c.base + BitVec.ofInt 64 (domainDelta c.adx)
abbrev Context.resumePC (c : Context) := c.base + 44#64
def dispatch (c : Context) (s : Cpu) := called c.base 39 (domainDelta c.adx) s
def jumpEvents (c : Context) (s : Cpu) : List Event := [(s.rip,callAt 39 (domainDelta c.adx),[⟨true,s.regs.get .rsp - 8#64,8⟩])]
def preludeTrace (c : Context) := entryEvents c.entry ++ jumpEvents c (reserved c.entry)
def callee (c : Context) := dispatch c (reserved c.entry)

structure Dispatched (c : Context) (u : Cpu) : Prop where
  active : Active c u
  path : c.Path c.entry (preludeTrace c) u
  outside : Outside c.frame.area (view c.entry) (view u)
  pc : u.rip = c.domain
  ret : u.mem.readSize .q (u.regs.get .rsp) = c.resumePC
  live : Live u
  first : u.regs.get .rdi = c.req.work
  stack : u.regs.get .rsp = c.frame.low - 8#64
  dest : u.regs.get .rbx = c.req.result
  point : u.regs.get .rbp = c.req.z
  poly : u.regs.get .r12 = c.req.poly
  value : u.regs.get .r13 = c.req.y
  roots : u.regs.get .r14 = c.req.work
  factors : u.regs.get .r15 = c.req.factors.base

theorem transfer_domain (c : Context) (u : Cpu) :
    let t := dispatch c u
    t.rip = c.domain ∧ t.regs.get .rsp = u.regs.get .rsp - 8#64 ∧
    t.mem = u.mem.writeSize .q (u.regs.get .rsp - 8#64) (c.resumePC) ∧ t.ms = u.ms ∧
    ∀ i, i ≠ .rsp → t.regs.get i = u.regs.get i := by
  simp [dispatch,called,Context.resumePC,Context.domain,Regs.get_set_same]
  intro i hi
  exact Regs.get_set_ne _ _ _ _ (Ne.symm hi)

theorem to_domain (h : Ready c c.entry) (l : Live c.entry)
    (entry : c.Path c.entry (entryEvents c.entry) s) (e : Initialized c.entry s)
    (a : Active c s) (away : Outside c.frame.area (view c.entry) (view s))
    (eq : s = reserved c.entry) (target : canonical c.domain = true) :
    Dispatched c (dispatch c s) := by
  have pos : s.rip = c.base + 39#64 := e.pc
  have st : s.regs.get .rsp = c.frame.low := e.stack

  obtain ⟨address,stack,m,alive,regs⟩ := transfer_domain c s
  have path : c.Path s (jumpEvents c s) (dispatch c s) := by
    refine Walk.main (child_call_replay s 39 (domainDelta c.adx) pos e.live target a.ready.code
      a.ready.rights (fragments c.adx).domainCallOK ?_ (by decide) ?_)
    · cases c.adx <;> decide +kernel
    · rw [st]
      rintro _ ⟨j,hj,rfl⟩
      have g := BatchInverse.Scratch.link h.layout.good (by change 8 ≤ 400;decide)
      exact h.write _ (.inl (g.area h.layout.good _
        (Crypto.ARM64.Imported.caller_region_contains_offset _ g.valid j hj)))
  have store : Outside c.frame.callee (view s) (view (dispatch c s)) := by
    have g := BatchInverse.Scratch.link h.layout.good (by change 8 ≤ 400;decide)
    intro p hp
    unfold view
    rw [m,st,Crypto.X86_64.byteView_write64]
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (Crypto.ARM64.Imported.caller_outside_delta _ g.valid p (fun hit => hp (g.inside p hit)))
  have iso := h.layout.good.isolated
  have active := a.step path (Preserved.stack store iso.1 iso.2.2.2)
  have outside : Outside c.frame.area (view c.entry) (view (dispatch c s)) := by
    intro p hp
    exact (store p (fun hit => hp (h.layout.good.inside 0 400 (by change 0+400 ≤ 520;decide) p hit))).trans (away p hp)
  have ret : (dispatch c s).mem.readSize .q ((dispatch c s).regs.get .rsp) = c.resumePC := by
    rw [m,stack,Crypto.X86_64.read64_write64]
  have live := alive.trans e.live
  have sp := stack.trans (congrArg (· - 8#64) st)

  have chain : c.Path c.entry (preludeTrace c) (dispatch c s) := by
    unfold preludeTrace
    rw [← eq]
    exact entry.append path
  refine ⟨active,chain,outside,address,ret,live,(regs .rdi (by decide)).trans e.first,sp,
    (regs .rbx (by decide)).trans e.registers.dest,
    (regs .rbp (by decide)).trans e.registers.point,
    (regs .r12 (by decide)).trans e.registers.poly,
    (regs .r13 (by decide)).trans e.registers.value,
    (regs .r14 (by decide)).trans e.registers.roots,
    (regs .r15 (by decide)).trans e.registers.factors⟩

theorem Ready.dispatch (h : Ready c c.entry) (l : Live c.entry) (target : canonical c.domain = true) :
    Dispatched c (callee c) := by
  obtain ⟨entry,e,a,away⟩ := h.reserve l
  exact to_domain h l entry e a away rfl target

end Crypto.Kzg.QuotientInDomain.X86_64
