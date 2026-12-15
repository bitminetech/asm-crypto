import Proofs.KzgBatchInverse.ARMExit
import Proofs.KzgBatchInverse.ARMReturned
import Proofs.KzgBatchInverse.ARMTables
import Proofs.KzgBatchInverse.ARMAdmission
import Proofs.KzgBatchInverse.ARMFragments

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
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
abbrev inv (c : Context) := receiver c.base .invert
abbrev mul (c : Context) := receiver c.base .forward
abbrev Path (c : Context) := LinkedExecution (imageAt c.base)

theorem target (c : Context) : Multiply.address c.inv = c.mul := by
  exact mul_base c.base

end Context

abbrev view (s : State) := s.mem

structure Ready (c : Context) (s : State) : Prop where
  layout : Layout c.req c.frame
  tables : Inversion.Constants c.frame c.inv s
  apart : Inversion.Separate c.req c.inv
  aligned : c.base.toNat % 4 = 0
  code : (wrapper c.base).CodeLoaded s.mem
  read : ∀ p, available c.req c.frame p → s.mem.canRead p 1 = true
  write : ∀ p, c.frame.area.Contains p ∨ c.req.dest.Contains p → s.mem.canWrite p 1 = true

variable {c : Context} {s t u : State} {es : List (InstructionObservation)}

theorem Ready.next (h : Ready c s) (path : c.Path s es t)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t := by
  exact ⟨h.layout,h.tables.next h.apart path same,h.apart,h.aligned,path.keeps_code h.code,
    fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.read p hp),
    fun p hp => (write_of_perm path.keeps_permissions _ _).trans (h.write p hp)⟩

structure Active (c : Context) (s : State) : Prop where
  ready : Ready c s
  saved : Saved c.entry s

theorem Active.next (a : Active c s) (path : c.Path s es t)
    (unchanged : Unchanged c.req c.frame (view s) (view t))
    (saved : ∀ p, c.frame.savedArea.Contains p → (view t).cells p = (view s).cells p) :
    Active c t := ⟨a.ready.next path unchanged,fun p hp => (saved p hp).trans (a.saved p hp)⟩

theorem Active.same (a : Active c s) (path : c.Path s es t) (equal : t.mem = s.mem) :
    Active c t := by
  apply a.next path
  · intro p _ _
    unfold view
    rw [equal]
  · intro p _
    unfold view
    rw [equal]

theorem Active.stack (a : Active c s) (path : c.Path s es t) {b : Region}
    (away : Outside b (view s) (view t)) (sub : ∀ p, b.Contains p → c.frame.area.Contains p)
    (apart : b.Disjoint c.frame.savedArea) : Active c t :=
  a.next path (.stack (away.widen sub)) (fun p h => away p (fun hp => apart p ⟨hp,h⟩))

theorem Active.output (a : Active c s) (path : c.Path s es t)
    (away : Outside c.req.dest (view s) (view t)) : Active c t :=
  a.next path (.output away) (fun p h => away p (fun hp => a.ready.layout.apart.1 p
    ⟨hp,a.ready.layout.good.inside (c.frame.bytes - c.frame.saved) c.frame.saved (by change 352 - 96 + 96 ≤ 352;decide) p h⟩))

end Crypto.Kzg.BatchInverse.ARM64
