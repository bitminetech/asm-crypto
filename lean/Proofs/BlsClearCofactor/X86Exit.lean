import Proofs.BlsClearCofactor.X86Cursor

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsClearCofactor.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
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

open Crypto.BlsG1Add.Standard.X86_64 (clear_register)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def cleared (s : Cpu) := step clear s
structure Cleared (s t : Cpu) : Prop where
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip+2#64
  status : t.regs.get .rax = 0#64

theorem clear_effect (h : s.ms = none) : Cleared s (cleared s) := by
  unfold cleared clear
  rw [clear_register _ _ h]
  exact ⟨h,by simp [Regs.get_set_ne],rfl,rfl,by simp [Regs.get_set_same]⟩

theorem Resources.frameRead (c : Resources base) : CanRead (entrySaved c.cpu) c.clip := by
  intro p a
  have hit := c.saved_inside p a
  exact ⟨(c.readStack p hit).1,(c.readStack p hit).2,.inr (.inl hit)⟩

theorem Resources.linkRead (c : Resources base) : CanRead (entryLink c.cpu) c.clip := by
  intro p a
  exact ⟨(c.readLink p a).1,(c.readLink p a).2,.inl (.inr (.inr (.inl a)))⟩

theorem exit_data (h : t.ms = none) (sp : t.regs.get .rsp = activeStack c.cpu) :
    DataGrants c.clip restoreCaller t := by
  apply restore_data t c.clip h
  intro i hi
  have addr : t.regs.get .rsp+8#64 = (entrySaved c.cpu).base := by
    rw [sp]
    unfold activeStack entrySaved savedBase
    change c.cpu.regs.get .rsp-56#64+8#64 = c.cpu.regs.get .rsp-48#64
    bv_omega
  rw [addr]
  by_cases inside : i < 48
  · exact c.frameRead _ (caller_region_contains_offset _ c.saved_valid _ inside)
  · have next : (entrySaved c.cpu).base+BitVec.ofNat 64 i =
        (entryLink c.cpu).base+BitVec.ofNat 64 (i-48) := by
      rw [show i = 48+(i-48) by omega,BitVec.ofNat_add]
      change c.cpu.regs.get .rsp-48#64+(48#64+_) = c.cpu.regs.get .rsp+_
      rw [← BitVec.add_assoc,BitVec.sub_add_cancel]
      simp
    rw [next]
    exact c.linkRead _ (caller_region_contains_offset _ c.linkValid _ (by change _ < 8;omega))

theorem exit_ready (x : Cursor c 12 s e) (h : Cleared s t) : ReturnReady c.cpu t := by
  refine ⟨h.stack.trans x.sp,h.live,c.returnCanonical,?_,c.saved_valid,?_⟩
  · rw [h.memory,byteView_read64,byteView_read64]
    apply read64_eq_of_cells
    intro i
    have hit := caller_region_contains_offset _ c.linkValid _ i.isLt
    exact congrArg (fun b => some (none,b))
      (x.outside _ (fun a => c.separate _ a (.inr (.inr (.inl hit)))))
  · rw [h.memory];exact x.saved

def finalState (s : Cpu) := execute restoreCaller (cleared s)

theorem exit_run (x : Cursor c 12 s e) :
    Walk base c.authority (scopeAt base c.cpu) s (parentTrace finish s) (finalState s) ∧
      Returned c.cpu (cleared s) (finalState s) := by
  have h := clear_effect x.live
  have ready := exit_ready x h
  have ret := restore_effect c.cpu (cleared s) ready
  have pc : s.rip = base + BitVec.ofNat 64 280 := by
    rw [x.pc]
    rename_i profile
    cases profile with
    | mk fast => cases fast <;> rfl
  have grants : DataGrants c.clip finish s := ⟨⟨[],rfl,by simp⟩,exit_data (c := c) h.live ready.stack⟩
  exact ⟨c.walk (fragment_replay boundary.2.2.1 pc x.code c.access grants ret.live),ret⟩

#print axioms exit_run
end Crypto.BlsClearCofactor.X86_64
