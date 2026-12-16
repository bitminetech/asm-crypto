import Proofs.KzgQuotientInDomain.ARMEntryTrace

namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ChaCha20.ARM64 (execute)

variable {c d : Context} {s t u v : State}

abbrev Context.domain (c : Context) := c.base + BitVec.ofInt 64 arm64DomainDelta
abbrev Context.resumePC (c : Context) := c.base + 68#64
def dispatch (_c : Context) (s : State) := execute (callAt 64 arm64DomainDelta) s
def jumpEvents (_c : Context) (s : State) := [instructionObservation (callAt 64 arm64DomainDelta) s]
def preludeTrace (c : Context) := entryEvents c.entry ++ jumpEvents c (reserved c.entry)
def callee (c : Context) := dispatch c (reserved c.entry)

structure Dispatched (c : Context) (u : State) : Prop where
  active : Active c u
  path : c.Path c.entry (preludeTrace c) u
  outside : Outside c.frame.area (view c.entry) (view u)
  pc : u.pc = c.domain
  ret : u.readReg64 .lr = c.resumePC
  live : Live u
  first : u.readReg64 .x0 = c.req.work
  stack : u.sp = c.frame.low
  dest : u.readReg64 .x19 = c.req.result
  point : u.readReg64 .x20 = c.req.z
  poly : u.readReg64 .x21 = c.req.poly
  value : u.readReg64 .x22 = c.req.y
  roots : u.readReg64 .x23 = c.req.work
  factors : u.readReg64 .x24 = c.req.factors.base
  inverse : u.readReg64 .x25 = c.req.reciprocals.base

theorem transfer_domain (c : Context) (u : State)
    (pc : u.pc = c.base + 64#64) :
    let t := dispatch c u
    t.pc = c.domain ∧ t.readReg64 .lr = c.resumePC ∧ t.sp = u.sp ∧ t.mem = u.mem ∧
    t.status = u.status ∧ ∀ i : BitVec 5, i ≠ 30#5 → t.regs.regs i = u.regs.regs i := by
  have target : u.pc + BitVec.ofInt 64 (arm64DomainDelta - ↑(64 : Nat)) = c.domain := by
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [dispatch,callAt,Crypto.Poly1305.ARM64.call_state,target,Context.resumePC]
  refine ⟨rfl,?_,rfl,rfl,rfl,?_⟩
  · simp [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,pc,
      BitVec.add_assoc,BitVec.ofNat_add]
  · intro i ne
    simp [State.setPC,State.writeReg64,RegFile.write,ne]

theorem to_domain (h : Ready c c.entry) (l : Live c.entry)
    (entry : c.Path c.entry (entryEvents c.entry) s) (e : Initialized c.entry s)
    (a : Active c s) (away : Outside c.frame.area (view c.entry) (view s))
    (eq : s = reserved c.entry) :
    Dispatched c (dispatch c s) := by
  have pos : s.pc = c.base + 64#64 := e.pc
  have st : s.sp = c.frame.low := e.stack

  obtain ⟨address,ret,stack,m,alive,regs⟩ := transfer_domain c s pos
  have live := alive.trans (e.live.trans l)
  have path : c.Path s (jumpEvents c s) (dispatch c s) :=
    jump (off := 64) fragments.domainCallOK (.call _) pos (by decide) a.ready.code (e.live.trans l) live
  have sp := stack.trans st

  have active := a.same path m
  have outside : Outside c.frame.area (view c.entry) (view (dispatch c s)) := by
    unfold view
    rw [m]
    exact away

  have chain : c.Path c.entry (preludeTrace c) (dispatch c s) := by
    unfold preludeTrace
    rw [← eq]
    exact entry.append path
  refine ⟨active,chain,outside,address,ret,live,(regs 0#5 (by decide)).trans e.first,sp,
    (regs 19#5 (by decide)).trans e.registers.dest,
    (regs 20#5 (by decide)).trans e.registers.point,
    (regs 21#5 (by decide)).trans e.registers.poly,
    (regs 22#5 (by decide)).trans e.registers.value,
    (regs 23#5 (by decide)).trans e.registers.roots,
    (regs 24#5 (by decide)).trans e.registers.factors,
    (regs 25#5 (by decide)).trans e.registers.inverse⟩

theorem Ready.dispatch (h : Ready c c.entry) (l : Live c.entry) :
    Dispatched c (callee c) := by
  obtain ⟨entry,e,a,away⟩ := h.reserve l
  exact to_domain h l entry e a away rfl

end Crypto.Kzg.QuotientInDomain.ARM64
