import Proofs.KzgQuotientInDomain.ARMExit
import Proofs.KzgQuotientInDomain.ARMTables
import Proofs.KzgQuotientInDomain.ARMRegisters
import Proofs.KzgQuotientInDomain.ARMCopy
import Proofs.KzgQuotientInDomain.ARMClear
import Proofs.KzgBatchInverse.ARMRuntime

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

structure Context where
  entry : State

namespace Context

abbrev base (c : Context) := c.entry.pc
abbrev frame (c : Context) := layoutAt c.entry
abbrev req (c : Context) := request c.entry
abbrev child (c : Context) := batchBase c.base
abbrev count (c : Context) := c.base + BitVec.ofInt 64 Image.arm64CountDelta
abbrev inv (c : Context) := BatchInverse.ARM64.receiver c.child .invert
abbrev mul (c : Context) := receiver c.base .mul
abbrev add (c : Context) := receiver c.base .add
abbrev sub (c : Context) := receiver c.base .sub
abbrev Path (c : Context) := LinkedExecution (imageAt c.base)

theorem target (c : Context) : BatchInverse.ARM64.Multiply.address c.inv = c.mul :=
  (BatchInverse.ARM64.Context.target ⟨{c.entry with pc := c.child}⟩).trans
    (mul_base c.base)

end Context

abbrev view (s : State) := s.mem

structure Fixed (c : Context) (a : Region) : Prop where
  valid : a.Valid
  away : c.frame.area.Disjoint a
  frozen : Frozen c.req a

def addRegion (c : Context) : Region := ⟨c.add,96⟩
def subRegion (c : Context) : Region := ⟨c.sub,96⟩

structure Ready (c : Context) (s : State) : Prop where
  layout : Layout c.req c.frame
  tables : BatchInverse.ARM64.Inversion.Constants c.frame c.inv s
  apart : Inversion.Separate c.req c.inv
  aligned : c.base.toNat % 4 = 0
  code : (wrapper c.base).CodeLoaded s.mem
  read : ∀ p, available c.req c.frame p → s.mem.canRead p 1 = true
  write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → s.mem.canWrite p 1 = true
  size : Literal c.req c.frame c.count
  countValue : (view s).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  countRead : ∀ p, (Region.mk c.count 8).Contains p → s.mem.canRead p 1 = true
  childCode : (BatchInverse.ARM64.wrapper c.child).CodeLoaded s.mem
  addCode : (FrAdd.ARM64.program c.add).CodeLoaded s.mem
  subCode : (FrSub.ARM64.program c.sub).CodeLoaded s.mem

variable {c : Context} {s t u : State} {es : List (InstructionObservation)}

theorem Ready.next (h : Ready c s) (path : c.Path s es t)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t := by
  have count := (h.size.stable same).trans h.countValue
  exact ⟨h.layout,Inversion.advance h.tables h.apart path same,h.apart,h.aligned,path.keeps_code h.code,
    fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.read p hp),
    fun p hp => (write_of_perm path.keeps_permissions _ _).trans (h.write p hp),
    h.size,count,h.addition,h.subtraction,
    fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.countRead p hp),
    path.keeps_code h.childCode,path.keeps_code h.addCode,path.keeps_code h.subCode⟩

structure Active (c : Context) (s : State) : Prop where
  ready : Ready c s
  saved : Saved c.entry s

theorem Active.step (a : Active c s) (path : c.Path s es t)
    (same : Preserved c.req c.frame (view s) (view t)) : Active c t :=
  ⟨a.ready.next path same.frame,fun p hp => (same.saved p hp).trans (a.saved p hp)⟩

theorem Active.same (a : Active c s) (path : c.Path s es t) (equal : t.mem = s.mem) :
    Active c t := a.step path (.same (by unfold view;rw [equal]))

theorem Active.output (a : Active c s) (path : c.Path s es t)
    (away : Outside c.req.dest (view s) (view t)) : Active c t :=
  a.step path (.result a.ready.layout away)

end Crypto.Kzg.QuotientInDomain.ARM64
