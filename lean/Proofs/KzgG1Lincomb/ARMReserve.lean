import Proofs.KzgBatchInverse.ARMRegisters
import Proofs.KzgG1Lincomb.ARMInitial

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside frameMem)
variable {c : Context}

theorem Ready.reserve (h : Ready c c.entry) (alive : Live c.entry) (input : c.req.Inputs (view c.entry)) :
    c.Path c.entry (entryEvents c) (captured c) ∧ Initialized c (captured c) ∧
    Outside c.frame.area (view c.entry) (view (captured c)) := by
  have e := initial_effect h alive input
  refine ⟨?_,e,by rw [e.memory];exact h.outside⟩
  have site : c.base = c.base + BitVec.ofNat 64 0 := by simp
  have r := h
  exact segment fragments.setupOK site r.code e.live

variable {s t : State}
open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
theorem Ready.next {es : Events} (h : Ready c s) (path : c.Path s es t) : Ready c t := by
  have perm := path.keeps_permissions
  refine ⟨h.layout,path.keeps_code h.code,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  exact Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.read p hp)


#print axioms Ready.reserve

end Crypto.Kzg.G1Lincomb.ARM64
