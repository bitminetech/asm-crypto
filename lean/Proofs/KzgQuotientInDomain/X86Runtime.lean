import Proofs.KzgQuotientInDomain.X86Exit
import Proofs.KzgQuotientInDomain.X86Tables
import Proofs.KzgQuotientInDomain.X86Registers
import Proofs.KzgQuotientInDomain.X86Copy
import Proofs.KzgQuotientInDomain.X86Clear
import Proofs.KzgQuotientInDomain.X86Index
import Proofs.KzgBatchInverse.X86Runtime

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

structure Context where
  entry : Cpu
  adx : Bool
  auth : Authority

namespace Context

abbrev base (c : Context) := c.entry.rip
abbrev frame (c : Context) := layoutAt c.entry
abbrev req (c : Context) := request c.entry
abbrev child (c : Context) := batch c.adx c.base
abbrev count (c : Context) := c.base + BitVec.ofInt 64 (countDelta c.adx)
abbrev inv (c : Context) := BatchInverse.X86_64.receiver c.adx c.child .invert
abbrev mul (c : Context) := receiver c.adx c.base .mul
abbrev add (c : Context) := receiver c.adx c.base .add
abbrev sub (c : Context) := receiver c.adx c.base .sub
abbrev Path (c : Context) := Walk c.adx c.base c.auth

theorem target (c : Context) : BatchInverse.X86_64.Multiply.address c.inv = c.mul :=
  (BatchInverse.X86_64.Context.target ⟨{c.entry with rip := c.child},c.adx,c.auth⟩).trans
    (mul_base c.adx c.base)

end Context

abbrev view (s : Cpu) := byteView s.mem

structure Fixed (c : Context) (a : Region) : Prop where
  valid : a.Valid
  away : c.frame.area.Disjoint a
  frozen : Frozen c.req a

def addRegion (c : Context) : Region := ⟨c.add,104⟩
def subRegion (c : Context) : Region := ⟨c.sub,100⟩

structure Ready (c : Context) (s : Cpu) : Prop where
  layout : Layout c.req c.frame
  tables : BatchInverse.X86_64.Inversion.Constants c.frame c.inv c.auth s
  apart : Inversion.Separate c.req c.inv
  code : loaded (instructions c.adx) c.base s
  rights : CodeAuthority (instructions c.adx) c.base c.auth
  read : ∀ p, available c.req c.frame p → canonical p = true ∧ c.auth.readable p
  write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → canonical p = true ∧ c.auth.writable p
  pool : (Crypto.Kzg.FrMul.X86_64.poolRegion (BatchInverse.X86_64.Multiply.address c.inv)).base.toNat % 8 = 0
  size : Literal c.req c.frame c.count
  countValue : (view s).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  childCode : loaded (BatchInverse.X86_64.instructions c.adx) c.child s
  childRights : CodeAuthority (BatchInverse.X86_64.instructions c.adx) c.child c.auth
  countRead : ∀ p, (Region.mk c.count 8).Contains p → canonical p = true ∧ c.auth.readable p
  addCode : loaded FrAdd.x86Instructions c.add s
  subCode : loaded FrSub.x86Instructions c.sub s
  addRights : CodeAuthority FrAdd.x86Instructions c.add c.auth
  subRights : CodeAuthority FrSub.x86Instructions c.sub c.auth

variable {c : Context} {s t u : Cpu} {es : List (Event)}

theorem Ready.transport (h : Ready c s) (stable : ∀ p, ¬c.auth.writable p → t.mem.read p = s.mem.read p)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t := by
  have count := (h.size.stable same).trans h.countValue
  exact ⟨h.layout,Inversion.advance h.tables h.apart stable h.rights.separate same,h.apart,
    Inversion.preserveCode (s := s) (t := t) stable h.rights.separate h.rights.code h.code,h.rights,h.read,h.write,h.pool,
    h.size,count,h.addition,h.subtraction,
    Inversion.preserveCode (s := s) (t := t) stable h.rights.separate h.childRights.code h.childCode,h.childRights,h.countRead,
    Inversion.preserveCode (s := s) (t := t) stable h.rights.separate h.addRights.code h.addCode,
    Inversion.preserveCode (s := s) (t := t) stable h.rights.separate h.subRights.code h.subCode,h.addRights,h.subRights⟩

theorem Ready.next (h : Ready c s) (path : c.Path s es t)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t :=
  h.transport path.keeps_unwritable same

structure Active (c : Context) (s : Cpu) : Prop where
  ready : Ready c s
  saved : Saved c.entry s

theorem Active.step (a : Active c s) (path : c.Path s es t)
    (same : Preserved c.req c.frame (view s) (view t)) : Active c t :=
  ⟨a.ready.next path same.frame,fun p hp => (same.saved p hp).trans (a.saved p hp)⟩

theorem Active.same (a : Active c s) (path : c.Path s es t) (equal : byteView t.mem = byteView s.mem) :
    Active c t := a.step path (.same (by unfold view;rw [equal]))

theorem Active.output (a : Active c s) (path : c.Path s es t)
    (away : Outside c.req.dest (view s) (view t)) : Active c t :=
  a.step path (.result a.ready.layout away)

end Crypto.Kzg.QuotientInDomain.X86_64
