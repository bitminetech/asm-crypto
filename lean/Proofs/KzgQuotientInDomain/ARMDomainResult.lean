import Proofs.KzgQuotientInDomain.ARMDomainCall

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ChaCha20.ARM64 (execute)

variable {c d : Context} {s t u v : State}
open Crypto.Kzg.Domain.Qualified.ARM64 (frame table scope)

structure DomainResult (c : Context) (t : State) : Prop where
  pc : t.pc = c.resumePC
  live : Live t
  regs : Registers c.entry t
  generated : Generated c.req.roots (view t)

theorem Dispatched.result (h : Dispatched c s) (r : Crypto.Kzg.Domain.Qualified.ARM64.Result c.domain s t) :
    DomainResult c t := by
  have roots : c.req.roots.base = s.readReg64 .x0 := by
    rw [← h.table_eq]
    rfl

  refine ⟨r.returns.trans h.ret,r.live,⟨r.abi.stack.trans h.stack,
    (congrFun r.abi.nonvolatile 1).trans h.dest,
    (congrFun r.abi.nonvolatile 2).trans h.point,
    (congrFun r.abi.nonvolatile 3).trans h.poly,
    (congrFun r.abi.nonvolatile 4).trans h.value,
    (congrFun r.abi.nonvolatile 5).trans h.roots,
    (congrFun r.abi.nonvolatile 6).trans h.factors,
    (congrFun r.abi.nonvolatile 7).trans h.inverse⟩,?_⟩

  intro i j
  rw [roots]

  have value := congrArg (fun w : Vector UInt8 32 => w[j.val]) (r.value i)
  simpa only [Crypto.Kzg.Domain.Qualified.ARM64.outputWord,Vector.getElem_ofFn] using value

def Stable (c : Context) (s t : State) :=
  ∀ p, ¬(scope c.domain s).exclusive p → (view t).cells p = (view s).cells p

theorem Dispatched.preserved (h : Dispatched c s) (st : Stable c s t) :
    Preserved c.req c.frame (view s) (view t) := by
  refine Preserved.external h.active.ready.layout (a := table s) ?_ h.table_in
  exact fun p hp hq => st p (fun hit => hit.elim (mt (h.frame_child p) hp) hq)

theorem Dispatched.shared (h : Dispatched c s) (st : Stable c s t) :
    ∀ p, c.req.shared p → (view t).cells p = (view c.entry).cells p := by
  intro p hp
  have l := h.active.ready.layout
  have a := l.apart p (.inl hp)
  exact ((h.preserved st).frame p a (l.valid.fixed p hp)).trans (h.outside p a)

structure ReturnedDomain (c : Context) (t : State) : Prop extends DomainResult c t where
  active : Active c t
  shared : ∀ p, c.req.shared p → (view t).cells p = (view c.entry).cells p

end Crypto.Kzg.QuotientInDomain.ARM64
