import Proofs.BlsG2InSubgroup.X86Run
import Proofs.BlsG2InSubgroup.X86Exit

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2InSubgroup.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsG2InSubgroupImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

variable {c d : Resources base} {i j : Slot} {r : Region} {n : Site}

open Crypto.X86_64 (byteView_write64 byteView_read64)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state callerStack)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Add.ARM64 (word_store_outside)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)

open Crypto.BlsG2Mul.Standard.X86_64 (parent_length)

theorem finish_public (x : Cursor c 3 s e) (y : Cursor d 3 t f) (same : Same c.cpu d.cpu) :
    parentTrace finish s = parentTrace finish t := by
  have a := x.publish.1
  have b := y.publish.1
  have pc := x.pc.trans y.pc.symm
  have eq := restore_public _ _ a.live b.live (by rw [a.pcEq,b.pcEq,pc])
    (by rw [a.stack,b.stack,x.sp,y.sp,same.frame_eq])
  rw [show finish = output ++ restoreCaller from rfl,
    Crypto.BlsG2Mul.Standard.X86_64.parent_trace_append,
    Crypto.BlsG2Mul.Standard.X86_64.parent_trace_append,x.publish.2,y.publish.2,
    pc,same.loc_eq,same.work]
  exact congrArg (_ ++ ·) eq

structure Complete (c : Resources base) (s : Cpu) (e : Trace) : Prop where
  path : Walk base c.authority (scopeAt base c.cpu) c.cpu e s
  value : (byteView s.mem).read64 (c.cpu.regs.get .rsi) = bit (test (inputPoint c.cpu))
  pc : s.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, s.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  status : s.regs.get .rax = 0#64
  live : s.ms = none
  frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.read p = c.cpu.mem.read p

attribute [local irreducible] finalState cleared
theorem complete (x : Cursor c 3 s e) :
    Complete c (finalState s) (e ++ parentTrace finish s) := by
  obtain ⟨path,ret⟩ := exit_run x
  have a := x.publish.1
  refine ⟨x.path.append path,?_,ret.pc,ret.stack,ret.saved,ret.status.trans a.status,ret.live,?_⟩
  · rw [ret.memory,a.memory,x.flag,BlsG1Add.ARM64.word_store_same]
  · rw [ret.memory]
    intro p hp
    exact (x.cleared_outside (fun h => hp (.inr h))).trans (x.outside _ hp)

theorem native_pair (same : Same c.cpu d.cpu) :
    ∃ l r e, e.length ≤ stepsBound ∧ Complete c l e ∧ Complete d r e := by
  obtain ⟨s,t,e,steps,x,y⟩ := run same 3 (by decide)
  have done := complete y
  rw [←finish_public x y same] at done
  refine ⟨_,_,_,?_,complete x,done⟩
  rw [stepsBound,List.length_append,parent_length]
  exact Nat.add_le_add_right steps _

#print axioms native_pair
end Crypto.BlsG2InSubgroup.X86_64
