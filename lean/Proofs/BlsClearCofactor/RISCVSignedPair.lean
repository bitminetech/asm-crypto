import Proofs.BlsClearCofactor.RISCVOutcome

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

open Crypto.BlsG2Mul.Standard.RISCV64 (read_view point_view restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
variable {other : CPU}

open Crypto.BlsG2MulNegX.RISCV64 (pos neg point clip linked_at_view CallRoute)
open Crypto.BlsG2MulNegX (positive negative)
private theorem view_point (sc : BorrowScope) (s : CPU) (p : Addr) :
    pointValue (view sc s).mem p = pointValue s.mem p := point_view sc s.mem p

private theorem view_input (sc : BorrowScope) (s : CPU) :
    BlsG2MulNegX.RISCV64.inputPoint (view sc s) = BlsG2MulNegX.RISCV64.inputPoint s := by
  unfold BlsG2MulNegX.RISCV64.inputPoint
  exact congrArg BlsG2Double.decode (read_view sc s.mem (point s))

theorem signed_complete (c : BlsG2MulNegX.RISCV64.Resources base) (w : Start entry c.cpu)
    (address : base = target entry.pc .signed)
    (incl : Included (BlsG2MulNegX.RISCV64.scopeAt c.cpu) (scopeAt entry)) :
    ∃ e t, Completed w .signed e ∧ CallRoute (clip c) t e := by
  let inner := clip c
  let sc := BlsG2MulNegX.RISCV64.scopeAt c.cpu
  obtain ⟨t,e,path,route,result⟩ := BlsG2MulNegX.RISCV64.native_call inner
  have rights := path.borrowed_accesses inner.permissions
  have initial : inner.cpu = view sc c.cpu := rfl
  obtain ⟨out,raw,viewed,frame⟩ := restore_replay (scope := sc) path c.cpu initial
  rw [initial,linked_at_view] at raw
  have plus := result.plus
  have minus := result.minus
  change pointValue t.mem (pos c.cpu) =
    BlsG2Double.coordinates (positive (BlsG2MulNegX.RISCV64.inputPoint inner.cpu)) at plus
  change pointValue t.mem (neg c.cpu) =
    BlsG2Double.coordinates (negative (BlsG2MulNegX.RISCV64.inputPoint inner.cpu)) at minus
  rw [viewed,view_point,initial,view_input] at plus minus
  have call := result.caller
  rw [viewed] at call
  refine ⟨e,t,complete_arithmetic w (embed_signed (entry := entry) (c.pc.trans address) raw)
    (incl.permissions rights) ⟨call.pc,call.sp,call.saved⟩ ⟨plus,minus⟩ ?_,route⟩
  intro p sp away
  apply frame
  rintro ⟨i,a⟩
  cases i with
  | stack => exact sp a
  | pos => exact away (.inl a)
  | neg => exact away (.inr a)

theorem signed_pair (c d : BlsG2MulNegX.RISCV64.Resources base)
    (w : Start entry c.cpu) (v : Start other d.cpu)
    (x : base = target entry.pc .signed) (y : base = target other.pc .signed)
    (a : Included (BlsG2MulNegX.RISCV64.scopeAt c.cpu) (scopeAt entry))
    (b : Included (BlsG2MulNegX.RISCV64.scopeAt d.cpu) (scopeAt other))
    (same : Public .signed c.cpu d.cpu) :
    ∃ e, e.length ≤ bound .signed ∧ Completed w .signed e ∧ Completed v .signed e := by
  obtain ⟨e,_,l,r⟩ := signed_complete c w x a
  obtain ⟨f,_,j,h⟩ := signed_complete d v y b
  have eq : e = f := BlsG2MulNegX.RISCV64.call_events r h
    ⟨same.pc,same.stack,same.x,same.y (by decide),same.z (.inl rfl),same.link⟩
  exact ⟨e,BlsG2MulNegX.RISCV64.call_count r,l,eq.symm ▸ j⟩

#print axioms signed_pair
end Crypto.BlsClearCofactor.RISCV64
