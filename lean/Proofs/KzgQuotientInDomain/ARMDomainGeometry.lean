import Proofs.KzgQuotientInDomain.ARMDispatch
import Proofs.KzgQuotientInDomain.ARMDomainSerial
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

open Crypto.Kzg.Domain.Qualified.ARM64 (frame table scope fixedRegions)
open Crypto.HMACSHA256 (stackRegion regionSlice)

def Context.regions (c : Context) := fixedRegions c.domain {c.entry with pc := c.domain}

theorem Dispatched.fixed (h : Dispatched c s) :
    fixedRegions c.domain s = c.regions := by
  have order := (Crypto.Kzg.Domain.Qualified.ARM64.roots_entry_registers c.domain s).2.2.1
  have original := (Crypto.Kzg.Domain.Qualified.ARM64.roots_entry_registers c.domain {c.entry with pc := c.domain}).2.2.1
  unfold Context.regions fixedRegions Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions Crypto.Kzg.RootsOfUnity.Qualified.ARM64.orderArea
  rw [order,original,h.pc]

def Context.imageCell (c : Context) (p : Address) := ∃ r ∈ c.regions, r.Contains p

theorem Dispatched.table_eq (h : Dispatched c s) : table s = c.req.roots := by
  unfold table
  rw [h.first]
  simp only [Request.roots,Request.scratch,regionSlice,RootsOfUnity.outputRegion,BitVec.add_zero]

theorem Dispatched.frame_eq (h : Dispatched c s) : frame s = c.frame.part 0 464 := by
  unfold frame
  rw [h.stack]
  exact (Stack.callee_eq c.frame).symm

theorem Dispatched.frame_in (h : Dispatched c s) :
    ∀ p, (frame s).Contains p → c.frame.area.Contains p := by
  rw [h.frame_eq]
  exact h.active.ready.layout.good.inside 0 464 (by change 0 + 464 ≤ 624;decide)

theorem Dispatched.frame_child (h : Dispatched c s) :
    ∀ p, (frame s).Contains p → c.frame.callee.Contains p := by
  rw [h.frame_eq]
  exact h.active.ready.layout.good.subset 0 464 0 464 (by decide) (by decide)
    (by change 0 + 464 ≤ 624;decide)

theorem Dispatched.table_in (h : Dispatched c s) :
    ∀ p, (table s).Contains p → c.req.writable p := by
  rw [h.table_eq]
  exact fun p hp => .inl (h.active.ready.layout.valid.rootPart p hp)

theorem Dispatched.apart (h : Dispatched c s) : (frame s).Disjoint (table s) :=
  fun p hit => h.active.ready.layout.apart p (.inr (h.table_in p hit.2)) (h.frame_in p hit.1)

theorem Dispatched.space (h : Dispatched c s) :
    464 ≤ (s.sp).toNat ∧ (s.sp).toNat % 16 = 0 := by
  rw [h.stack]
  have space := h.active.ready.layout.good.room
  have align := h.active.ready.layout.stack
  change 624 ≤ (c.entry.sp).toNat at space
  simp only [Context.frame,layoutAt,Stack.low,BitVec.toNat_sub,BitVec.toNat_ofNat] at align ⊢
  omega

end Crypto.Kzg.QuotientInDomain.ARM64
