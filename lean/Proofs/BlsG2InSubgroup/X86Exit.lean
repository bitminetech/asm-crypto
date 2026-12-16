import Proofs.BlsG2InSubgroup.X86Mask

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

open Crypto.BlsG1Add.Standard.X86_64 (clear_register)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

open Crypto.Poly1305.X86_64 (data_grants_append execute_append)
open Crypto.BlsG2Mul.Standard.X86_64 (parent_trace_append)
open Crypto.BlsG1Add.ARM64 (word_store_same)
def output := collect ++ storeFlag
def cleared (s : Cpu) := execute output s

theorem Cursor.publish (x : Cursor c 3 s e) :
    Published s (cleared s) (bit (test (inputPoint c.cpu))) (s.rip+139#64) ∧
    parentTrace output s = scanEvents s.rip (loc c.cpu .result) 12 ++
      tailEvents (s.rip+122#64) (c.cpu.regs.get .rsi) := by
  obtain ⟨a,tr⟩ := scan_effect s 12 x.live
  obtain ⟨b,t⟩ := X86_64.publish _ a.live
  have pc : position s.rip 12 = s.rip+122#64 := by simp [position,BitVec.add_assoc]
  rw [cleared,show output = scan 12 ++ storeFlag from rfl,execute_append,parent_trace_append,
    tr,t,a.rip,pc,a.flag,x.flag,x.dst]
  refine ⟨⟨b.live,b.stack.trans a.sp,?_,by rw [b.pcEq,a.rip,pc,BitVec.add_assoc];rfl,b.status⟩,rfl⟩
  rw [b.memory,a.mem,a.flag,a.value,accum_eq,x.dst,aggregate_zero x.values.final]
  rfl

theorem Cursor.output_data (x : Cursor c 3 s e) : DataGrants c.clip output s := by
  have m := (scan_effect s 12 x.live).1
  have a := selected _ m.live
  rw [show output = scan 12 ++ (selectBit ++ [saveBit,clear]) from rfl,data_grants_append,
    data_grants_append]
  refine ⟨x.scan_data 12 (by decide),⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    ⟨_,save_events _,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  intro access hit p byte
  obtain rfl := List.mem_singleton.mp hit
  obtain ⟨i,hi,rfl⟩ := byte
  change i < 8 at hi
  simp only [a.flag,m.flag,x.flag]
  have grant := caller_region_contains_offset _ c.flagValid i hi
  exact ⟨(c.writes _ (.inr grant)).1,(c.writes _ (.inr grant)).2,.inr grant⟩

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
  have addr : t.regs.get .rsp+872#64 = (entrySaved c.cpu).base := by
    rw [sp]
    unfold activeStack entrySaved savedBase
    change c.cpu.regs.get .rsp-920#64+872#64 = c.cpu.regs.get .rsp-48#64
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


theorem Cursor.cleared_outside (x : Cursor c 3 s e) {p : Val}
    (away : ¬(flagRegion c.cpu).Contains p) : (cleared s).mem.read p = s.mem.read p := by
  apply byte_from_cells
  rw [x.publish.1.memory,x.flag,word_store_outside _ _ _ c.flagValid away]

theorem exit_ready (x : Cursor c 3 s e) : ReturnReady c.cpu (cleared s) := by
  have h := x.publish.1
  refine ⟨h.stack.trans x.sp,h.live,c.returnCanonical,?_,c.saved_valid,?_⟩
  · rw [byteView_read64,byteView_read64]
    apply read64_eq_of_cells
    intro i
    have hit := caller_region_contains_offset _ c.linkValid _ i.isLt
    have dis := fun a => c.separate _ a (.inr (.inr (.inl hit)))
    exact congrArg (fun b => some (none,b))
      ((x.cleared_outside (fun p => dis (.inr p))).trans (x.outside _ dis))
  · intro p hit
    exact (x.cleared_outside (fun a => c.flagApart p ⟨c.saved_inside p hit,a⟩)).trans (x.saved _ hit)

def finalState (s : Cpu) := execute restoreCaller (cleared s)

theorem exit_run (x : Cursor c 3 s e) :
    Walk base c.authority (scopeAt base c.cpu) s (parentTrace finish s) (finalState s) ∧
      Returned c.cpu (cleared s) (finalState s) := by
  have ready := exit_ready x
  have ret := restore_effect c.cpu (cleared s) ready
  have pc : s.rip = base + BitVec.ofNat 64 92 := by
    rw [x.pc]
    rename_i profile
    cases profile with
    | mk fast => cases fast <;> rfl
  have grants : DataGrants c.clip finish s := by
    rw [show finish = output ++ restoreCaller from rfl,data_grants_append]
    exact ⟨x.output_data,exit_data (c := c) ready.live ready.stack⟩
  have eq : execute finish s = finalState s := execute_append output restoreCaller s
  have walk := c.walk (fragment_replay boundary.2.2.1 pc x.code c.access grants (by rw [eq];exact ret.live))
  rw [eq] at walk
  exact ⟨walk,ret⟩

#print axioms exit_run
end Crypto.BlsG2InSubgroup.X86_64
