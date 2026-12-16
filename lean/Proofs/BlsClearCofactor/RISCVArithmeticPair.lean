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

theorem add_complete (c : BlsG2Add.RISCV64.Caller base) (w : Start entry c.cpu)
    (address : base = target entry.pc .add)
    (incl : Included (BlsG2Add.RISCV64.scopeAt c.cpu) (scopeAt entry)) :
    ∃ e t, Completed w .add e ∧ BlsG2Add.RISCV64.CallRoute (BlsG2Add.RISCV64.clip c) t e := by
  let sc := BlsG2Add.RISCV64.scopeAt c.cpu
  let inner := BlsG2Add.RISCV64.clip c
  obtain ⟨t,e,path,route,result⟩ := BlsG2Add.RISCV64.native_call inner
  have rights := path.borrowed_accesses inner.permissions
  obtain ⟨out,original,small,frame⟩ := BlsG2Add.RISCV64.Path.restore (scope := sc) (actual := c.cpu) path rfl
  have call := result.caller
  have value := result.value
  rw [small] at call value
  have loc : inner.cpu.pc = BlsG2Mul.Standard.RISCV64.addBase (arithmetic entry).pc := by
    refine c.pc.trans (address.trans ?_)
    exact (add_location entry).symm
  have full := embed_arithmetic (entry := entry)
    (BlsG2Mul.Standard.RISCV64.embed_add (entry := arithmetic entry) (childStart := inner.cpu) loc original)
  refine ⟨e,t,complete_arithmetic w full (incl.permissions rights)
    ⟨call.pc,call.sp,call.saved⟩ ?_ (fun p x y => frame p (fun u => u.elim y x)),route⟩
  change pointValue (restrictMem sc out.mem) (c.cpu.reg 12#5) =
    BlsG2Add.reference (readPoint (restrictMem sc c.cpu.mem) (c.cpu.reg 10#5)) (readPoint (restrictMem sc c.cpu.mem) (c.cpu.reg 11#5)) at value
  simp only [point_view,read_view] at value
  exact value

theorem add_pair (c d : BlsG2Add.RISCV64.Caller base) (w : Start entry c.cpu) (v : Start other d.cpu)
    (x : base = target entry.pc .add) (y : base = target other.pc .add)
    (a : Included (BlsG2Add.RISCV64.scopeAt c.cpu) (scopeAt entry))
    (b : Included (BlsG2Add.RISCV64.scopeAt d.cpu) (scopeAt other))
    (same : Public .add c.cpu d.cpu) :
    ∃ e, e.length ≤ bound .add ∧ Completed w .add e ∧ Completed v .add e := by
  obtain ⟨e,_,l,r⟩ := add_complete c w x a
  obtain ⟨f,_,j,h⟩ := add_complete d v y b
  have eq : e = f := BlsG2Add.RISCV64.call_public (BlsG2Add.RISCV64.clip c) (BlsG2Add.RISCV64.clip d)
    ⟨same.pc,same.stack,same.x,same.y (by decide),same.z (.inr rfl),same.link⟩ r h
  exact ⟨e,(BlsG2Add.RISCV64.route_count r).le,l,eq.symm ▸ j⟩

#print axioms add_pair


theorem double_complete (c : BlsG2Double.RISCV64.Caller base) (w : Start entry c.cpu)
    (address : base = target entry.pc .double)
    (incl : Included (BlsG2Double.RISCV64.scopeAt c.cpu) (scopeAt entry)) :
    ∃ e t, Completed w .double e ∧ BlsG2Double.RISCV64.Transcript (BlsG2Double.RISCV64.clip c) t e := by
  let sc := BlsG2Double.RISCV64.scopeAt c.cpu
  let inner := BlsG2Double.RISCV64.clip c
  obtain ⟨t,e,path,route,result⟩ := BlsG2Double.RISCV64.serial inner
  have rights := path.borrowed_accesses inner.permissions
  obtain ⟨out,original,small,frame⟩ := BlsG2Double.RISCV64.Path.restore (scope := sc) (actual := c.cpu) path rfl
  have call := result.caller
  have value := result.value
  rw [small] at call value
  have loc : inner.cpu.pc = BlsG2Mul.Standard.RISCV64.doubleBase (arithmetic entry).pc := by
    refine c.pc.trans (address.trans ?_)
    exact (double_location entry).symm.trans (BlsG2Mul.Standard.RISCV64.double_location _)
  have full := embed_arithmetic (entry := entry)
    (BlsG2Mul.Standard.RISCV64.embed_double (entry := arithmetic entry) (childStart := inner.cpu) loc original)
  refine ⟨e,t,complete_arithmetic w full (incl.permissions rights)
    ⟨call.pc,call.sp,call.saved⟩ ?_ (fun p x y => frame p (fun u => u.elim y x)),route⟩
  change pointValue (restrictMem sc out.mem) (c.cpu.reg 11#5) =
    BlsG2Double.reference (readPoint (restrictMem sc c.cpu.mem) (c.cpu.reg 10#5)) at value
  simp only [point_view,read_view] at value
  exact value

theorem double_pair (c d : BlsG2Double.RISCV64.Caller base) (w : Start entry c.cpu) (v : Start other d.cpu)
    (x : base = target entry.pc .double) (y : base = target other.pc .double)
    (a : Included (BlsG2Double.RISCV64.scopeAt c.cpu) (scopeAt entry))
    (b : Included (BlsG2Double.RISCV64.scopeAt d.cpu) (scopeAt other))
    (same : Public .double c.cpu d.cpu) :
    ∃ e, e.length ≤ bound .double ∧ Completed w .double e ∧ Completed v .double e := by
  obtain ⟨e,_,l,r⟩ := double_complete c w x a
  obtain ⟨f,_,j,h⟩ := double_complete d v y b
  have eq : e = f := BlsG2Double.RISCV64.transcript_public (BlsG2Double.RISCV64.clip c) (BlsG2Double.RISCV64.clip d)
    ⟨same.pc,same.stack,same.x,same.y (by decide),same.link⟩ r h
  exact ⟨e,(BlsG2Double.RISCV64.transcript_count r).le,l,eq.symm ▸ j⟩

#print axioms double_pair

end Crypto.BlsClearCofactor.RISCV64
