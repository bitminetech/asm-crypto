import Proofs.BlsG2Decode.RISCVLaunch
import Proofs.BlsG2Uncompress.RISCVCallerMemory
import Proofs.HMACSHA256.RISCV64Frame
import Proofs.BlsG1InSubgroup.RISCVScalarFixed

set_option maxRecDepth 22000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.RISCV64 (Access)
open Crypto.BlsG2Uncompress.RISCV64 (read_region write_region)
open Crypto.BlsG1Uncompress.RISCV64 (insn statusOp)
open Crypto.Poly1305.RISCV64 (savedOffset savedBase frameSlotAddress callerLeave PublicFlow reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots FrameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_final_fetch)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1InSubgroup.RISCV64 (RegionCells)

def callerInput (s : CPU) : Region := ⟨s.reg 10#5, 96⟩
def callerOutput (s : CPU) : Region := ⟨s.reg 11#5, 288⟩

structure CallerMemory (s : CPU) : Prop where
  room : 3904 ≤ (s.reg 2#5).toNat
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  inputAlign : (s.reg 10#5).toNat % 8 = 0
  outputAlign : (s.reg 11#5).toNat % 8 = 0
  inputValid : (callerInput s).Valid
  outputValid : (callerOutput s).Valid
  stackInput : (fullStack s).Disjoint (callerInput s)
  stackOutput : (fullStack s).Disjoint (callerOutput s)
  outputInput : (callerOutput s).Disjoint (callerInput s)
  readInput : ∀ p, (callerInput s).Contains p → s.mem.canRead p 1 = true
  readStack : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (fullStack s).Contains p → s.mem.canWrite p 1 = true
  writeOutput : ∀ p, (callerOutput s).Contains p → s.mem.canWrite p 1 = true

theorem full_stack_base {s : CPU} (h : CallerMemory s) :
    (fullStack s).base.toNat = (s.reg 2#5).toNat - 3904 :=
  BlsFpFromBytes.StandardRISCV64.stack_sub _ h.room

theorem full_stack_valid {s : CPU} (h : CallerMemory s) : (fullStack s).Valid := by
  unfold Region.Valid
  rw [full_stack_base h]
  change (s.reg 2#5).toNat - 3904 + 3904 ≤ 2^64
  have top := (s.reg 2#5).isLt
  omega

theorem saved_address (s : CPU) : (savedSlot s).base = savedBase s := by
  unfold savedSlot savedBase slice fullStack
  dsimp only
  bv_omega

theorem saved_valid {s : CPU} (h : CallerMemory s) : (savedSlot s).Valid :=
  slice_valid _ 3792 104 (full_stack_valid h) (by change 3792 + 104 ≤ 3904; decide) (by decide)

theorem saved_inside {s : CPU} (h : CallerMemory s) {p : Addr} (hit : (savedSlot s).Contains p) :
    (fullStack s).Contains p :=
  slice_inside _ 3792 104 (full_stack_valid h) (by change 3792 + 104 ≤ 3904; decide) (by decide) p hit

theorem capture_outside {base : Addr} {s t : CPU} (h : CallerMemory s)
    (launch : ParserEntered base s t) (p : Addr) (outside : ¬(savedSlot s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  rw [launch.memory]
  apply writeWords_outside
  have valid := saved_valid h
  by_contra! close
  have hit := caller_region_contains_offset (savedSlot s) valid (p - savedBase s).toNat
    (show (p - savedBase s).toNat < (savedSlot s).bytes from close)
  rw [saved_address, Crypto.ARM64.Imported.address_reconstruct] at hit
  exact outside hit

theorem full_stack_aligned {s : CPU} (h : CallerMemory s) :
    (fullStack s).base.toNat % 8 = 0 := by
  rw [full_stack_base h]
  have := h.stackAlign
  have := h.room
  omega

theorem slot_index_bound (slot : Crypto.HMACSHA256.RISCV64.FrameSlot) (member : slot ∈ frameSlots) :
    slot.index < 13 := by
  have all : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  exact all slot member

theorem stack_slot_address (s : CPU) (slot : Crypto.HMACSHA256.RISCV64.FrameSlot) :
    savedBase s + BitVec.ofNat 64 (8 * slot.index) =
      (fullStack s).base + BitVec.ofNat 64 (3792 + 8 * slot.index) := by
  rw [← saved_address s]
  simp only [savedSlot, slice, BitVec.ofNat_add]
  bv_omega

theorem launch_write {s : CPU} {m : Crypto.RISCV64.Memory}
    (h : CallerMemory s) (grant : ∀ p, (fullStack s).Contains p → m.canWrite p 1 = true) :
    ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 304 + savedOffset 304 slot) .double).permitted m = true := by
  intro slot member
  have addr : reservedStack s 304 + savedOffset 304 slot = savedBase s + BitVec.ofNat 64 (8 * slot.index) := by
    simp only [reservedStack, savedOffset, savedBase, BitVec.ofNat_add]
    bv_omega
  rw [addr, stack_slot_address]
  exact write_region _ _ (full_stack_valid h) grant .double _ (by
    have := slot_index_bound slot member
    change 3792 + 8 * slot.index + 8 ≤ 3904
    omega) (full_stack_aligned h) (by change (3792 + 8 * slot.index) % 8 = 0; omega)

def savedImage (s : CPU) : CPU :=
  s.write (writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13)

def Saved (s t : CPU) : Prop := RegionCells (savedSlot s) (savedImage s) t

theorem frame_word {initial s : CPU} (h : CallerMemory initial) (saved : Saved initial s)
    (sp : s.reg 2#5 = initial.reg 2#5 - 416#64) (slot : FrameSlot) (member : slot ∈ frameSlots) :
    s.mem.read64 (frameSlotAddress 304 s slot) = initial.reg slot.register := by
  have addr : frameSlotAddress 304 s slot =
      (savedSlot initial).base + BitVec.ofNat 64 (8 * slot.index) := by
    rw [frameSlotAddress, sp, saved_address]
    simp only [savedOffset, savedBase, BitVec.ofNat_add]
    bv_omega
  have index := slot_index_bound slot member
  have fixed : slot = frameSlot slot.index := by
    have all : ∀ a ∈ frameSlots, a = frameSlot a.index := by decide +kernel
    exact all slot member
  have same := saved.word (saved_valid h) (8 * slot.index) (by change 8 * slot.index + 8 ≤ 104; omega)
  rw [addr, same]
  rw [saved_address]
  exact (writeWords_word initial.mem (savedBase initial) (fun i => initial.reg (frameSlot i).register) 13
    slot.index index (by decide)).trans (congrArg (fun f : FrameSlot => initial.reg f.register) fixed.symm)

theorem finish_read {s initial : CPU} {m : Crypto.RISCV64.Memory} (h : CallerMemory initial)
    (sp : s.reg 2#5 = initial.reg 2#5 - 416#64)
    (read : ∀ p, (fullStack initial).Contains p → m.canRead p 1 = true) :
    ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 304 slot) .double).permitted m = true := by
  intro slot member
  have addr : s.reg 2#5 + savedOffset 304 slot = savedBase initial + BitVec.ofNat 64 (8 * slot.index) := by
    rw [sp]
    simp only [savedOffset, savedBase, BitVec.ofNat_add]
    bv_omega
  rw [addr, stack_slot_address]
  refine read_region _ _ (full_stack_valid h) read .double _ ?_ (full_stack_aligned h) ?_
  · have := slot_index_bound slot member
    change 3792 + 8 * slot.index + 8 ≤ 3904
    omega
  · change (3792 + 8 * slot.index) % 8 = 0
    omega

theorem finish_data (ok : Bool) (s : CPU)
    (read : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 304 slot) .double).permitted s.mem = true) :
    DataGrants (finish ok) s := by
  rw [finish, show statusOp ok :: List.map Op.core (callerLeave 304) =
    [statusOp ok] ++ List.map Op.core (callerLeave 304) from rfl, Crypto.AES128CTR.RISCV64.data_grants_append]
  refine ⟨DataGrants.no_memory _ _ (by cases ok <;> decide +kernel), ?_⟩
  apply Crypto.AES128CTR.RISCV64.caller_leave_data
  have sp : (runDecoded [statusOp ok] s).reg 2#5 = s.reg 2#5 := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    cases ok <;> decide +kernel
  have mem : (runDecoded [statusOp ok] s).mem = s.mem := by cases ok <;> rfl
  simpa only [sp, mem] using read

theorem finish_public (ok : Bool) {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (finish ok) s = observations (finish ok) t := by
  let front := (finish ok).take 15
  let last : Op := insn .ret 2
  have parts : finish ok = front ++ [last] := by cases ok <;> decide +kernel
  rw [parts]
  apply public_final_fetch (known := [2#5])
  · cases ok <;> decide +kernel
  · exact ⟨pc, fun r h => by rw [List.mem_singleton.mp h]; exact sp⟩
  · intro u
    rfl

structure FinishResult (initial s out : CPU) (ok : Bool) : Prop where
  status : out.reg 10#5 = (if ok then 0#64 else 10#64)
  stack : out.reg 2#5 = initial.reg 2#5
  pc : out.pc = initial.reg 1#5
  saved : ∀ slot ∈ frameSlots, out.reg slot.register = initial.reg slot.register
  gp : out.reg 3#5 = s.reg 3#5
  tp : out.reg 4#5 = s.reg 4#5

theorem finish_result {initial s : CPU} (ok : Bool) (h : CallerMemory initial)
    (stack : s.reg 2#5 = initial.reg 2#5 - 416#64) (saved : Saved initial s)
    (aligned : (initial.reg 1#5).toNat % 2 = 0) :
    FinishResult initial s (returned ok s) ok ∧ (returned ok s).mem = s.mem := by
  have abi := returned_effect ok s
  have savedReg (slot : FrameSlot) (member : slot ∈ frameSlots) :
      (returned ok s).reg slot.register = initial.reg slot.register :=
    (returned_saved ok s slot member).trans (frame_word h saved stack slot member)
  have link : s.mem.read64 (s.reg 2#5 + 304#64) = initial.reg 1#5 :=
    frame_word h saved stack ⟨0,1#5⟩ (by decide +kernel)
  have mask : initial.reg 1#5 &&& ~~~(1#64) = initial.reg 1#5 := Crypto.HMACSHA256.RISCV64.aligned_link _ aligned
  have gp : (returned ok s).reg 3#5 = s.reg 3#5 := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    cases ok <;> decide +kernel
  have tp : (returned ok s).reg 4#5 = s.reg 4#5 := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    cases ok <;> decide +kernel
  refine ⟨⟨abi.1, ?_, ?_, savedReg, gp, tp⟩, abi.2.2⟩
  · rw [abi.2.1, stack]
    bv_omega
  · rw [returned_address, link, mask]

#print axioms full_stack_base
#print axioms full_stack_valid
#print axioms saved_address
#print axioms saved_valid
#print axioms saved_inside
#print axioms capture_outside
#print axioms full_stack_aligned
#print axioms slot_index_bound
#print axioms stack_slot_address
#print axioms launch_write
#print axioms frame_word
#print axioms finish_read
#print axioms finish_data
#print axioms finish_public
#print axioms finish_result

end Crypto.BlsG2Decode.RISCV64
