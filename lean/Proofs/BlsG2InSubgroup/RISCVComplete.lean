import Proofs.BlsG2InSubgroup.RISCVExit
import Proofs.BlsG1Add.ARMInfinityMemory
import Proofs.BlsG2InSubgroup.RISCVLeave

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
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

open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_scope restricted_exec)
open Crypto.BlsG2Mul.Standard.RISCV64 (clipped_loaded)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64.Linked (fragment_replay checkFragment)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {c : Resources base} {i : Nat} {n : Site}

variable {d : Resources base} {env : c.Environment} {env' : d.Environment}

open Crypto.BlsG2Mul.Standard.RISCV64 (observations_count)


open Crypto.X25519.Invert.RISCV64 (dataGrants_append observations_append)
open Crypto.ARM64.Imported (canRead_write64)


open Crypto.BlsG1Add.ARM64 (word_store_outside word_store_same)

structure Complete (env : c.Environment) (s : CPU) (e : Trace) : Prop where
  history : ∃ m a, History env e m s a
  value : s.mem.read64 (c.cpu.reg 11) = bit (test (inputPoint c.cpu))
  caller : Returned c.cpu s
  platform : Platform c.cpu s
  frame : ∀ p, ¬(scopeAt c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

theorem Cursor.written (x : Cursor env 3 s e) :
    (execute output s).mem = s.mem.write64 (c.cpu.reg 11) (bit (test (inputPoint c.cpu))) := by
  rw [(output_effect s).1.mem,x.flag,x.dst,aggregate_zero x.values.final];rfl

theorem Cursor.returned (x : Cursor env 3 s e) : Returned c.cpu (execute finish s) := by
  have h := (output_effect s).1
  rw [show finish = output ++ leave from rfl,run_append]
  refine release ?_ c.frame_valid (h.stack.trans x.stack) c.returnAligned
    (x.untouched.trans h.kept) h.status
  intro p hp
  rw [x.written,word_store_outside _ _ _ c.flagValid (fun a => c.flagApart p ⟨c.frame_inside p hp,a⟩)]
  exact x.saved p hp

theorem complete (x : Cursor env 3 s e) :
    Complete env (execute finish s) (e ++ observations finish s) := by
  obtain ⟨m,a,h⟩ := x.history
  obtain ⟨path,rights⟩ := finish_run x
  obtain ⟨_,_,r⟩ := arithmetic_retire env.toAmbient (0+e.length) x.stable.program path rights h.live
  have mem : (execute finish s).mem = (execute output s).mem := by
    rw [show finish = output ++ leave from rfl,run_append]
    exact (leave_effect _).1
  refine ⟨⟨_,_,h.append r⟩,?_,x.returned,x.platform.trans (platform x.stable.program path),?_⟩
  · rw [mem,x.written,word_store_same]
  · intro p hp
    rw [mem,x.written,word_store_outside _ _ _ c.flagValid (fun a => hp (.inr a))]
    exact x.stable.outside p hp

theorem native_pair (env : c.Environment) (env' : d.Environment) (same : Same c.cpu d.cpu) :
    ∃ l r e, e.length ≤ stepsBound ∧ Complete env l e ∧ Complete env' r e := by
  obtain ⟨s,t,e,steps,x,y⟩ := run env env' same 3 (by decide)
  have done := complete y
  have pc : s.pc = t.pc := by rw [x.pc,y.pc,same.pc]
  have sp : s.reg 2 = t.reg 2 := by rw [x.stack,y.stack,same.stack]
  have dst : s.reg 9 = t.reg 9 := by rw [x.dst,y.dst,same.loc_eq]
  have flag : s.reg 20 = t.reg 20 := by rw [x.flag,y.flag,same.work]
  rw [←finish_public pc sp dst flag] at done
  refine ⟨_,_,_,?_,complete x,done⟩
  rw [stepsBound,List.length_append,observations_count]
  exact Nat.add_le_add_right steps _

#print axioms native_pair
end Crypto.BlsG2InSubgroup.RISCV64
