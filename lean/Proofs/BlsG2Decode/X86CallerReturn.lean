import Proofs.BlsG2Decode.X86SubgroupEntry
import Proofs.BlsG2Uncompress.PointMemory
import Proofs.BlsG1InSubgroup.X86FieldNumeric

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.BlsG2Uncompress.X86_64 (outputCopy output_copy_observations)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_word savedBase savedOffset)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint copyWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem point_slice (s : Cpu) : pointSlot s = slice (fullStack s) 3616 288 := by
  unfold pointSlot fullStack slice
  congr 1
  bv_omega

theorem flag_slice (s : Cpu) : flagSlot s = slice (fullStack s) 3904 8 := by
  unfold flagSlot fullStack slice
  congr 1
  bv_omega

theorem read_flag_grant {adx base rights s} {t : Cpu} (res : WrapperResources adx base rights s)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 360#64) :
    ∀ p, DataByte ⟨false, t.regs.get .rsp + 288#64, 8⟩ p → X86.canonical p = true ∧ rights.readable p := by
  rintro p ⟨j, fits, rfl⟩
  change j < 8 at fits
  have valid : (flagSlot s).Valid := by
    rw [flag_slice]
    exact slice_valid _ _ _ res.extent (by change _ ≤ 3984; decide) (by decide)
  have held := caller_region_contains_offset (flagSlot s) valid j fits
  change (flagSlot s).Contains (s.regs.get .rsp - 360#64 + 288#64 + BitVec.ofNat 64 j) at held
  rw [sp]
  exact res.read _ (slice_inside _ _ _ res.extent (by change _ ≤ 3984; decide) (by decide) _ (flag_slice s ▸ held))

def callerOutput (s : Cpu) : Region := ⟨s.regs.get .rsi, 288⟩

def callerPoint (s t : Cpu) := readPoint (byteView t.mem) (s.regs.get .rsi)

structure CallerABI (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  returnPC : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  live : t.ms = none

def returnSlots (s : Cpu) : Region := slice (fullStack s) 3928 56

theorem return_slot_base (s : Cpu) : (returnSlots s).base = savedBase s := by
  unfold returnSlots fullStack slice savedBase
  dsimp only
  bv_omega

theorem return_slot_valid {adx base rights s} (res : WrapperResources adx base rights s) :
    (returnSlots s).Valid :=
  slice_valid _ _ _ res.extent (by change 3928 + 56 ≤ 3984; decide) (by decide)

def KeptSlots (s t : Cpu) : Prop :=
  ∀ p, (returnSlots s).Contains p → t.mem.read p = (pushedMemory s 6).read p

theorem KeptSlots.relay {s a b : Cpu} (old : KeptSlots s a)
    (link : ∀ p, (returnSlots s).Contains p → b.mem.read p = a.mem.read p) : KeptSlots s b :=
  fun p hp => (link p hp).trans (old p hp)

structure OutputStatic (rights : Authority) (s : Cpu) : Prop where
  valid : (callerOutput s).Valid
  write : ∀ p, (callerOutput s).Contains p → X86.canonical p = true ∧ rights.writable p
  apart : (fullStack s).Disjoint (callerOutput s)
  link : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

private theorem read_return_slots {adx base rights s} {t : Cpu} (res : WrapperResources adx base rights s)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 360#64) :
    ∀ i ≤ 6, ∀ p, DataByte ⟨false, t.regs.get .rsp + 312#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      X86.canonical p = true ∧ rights.readable p := by
  intro i fits p held
  obtain ⟨j, bound, rfl⟩ := held
  change j < 8 at bound
  have address : t.regs.get .rsp + 312#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j =
      (returnSlots s).base + BitVec.ofNat 64 (8 * i + j) := by
    rw [sp, return_slot_base, BitVec.ofNat_add]
    unfold savedBase
    bv_omega
  dsimp only
  rw [address]
  exact res.read _ (slice_inside _ 3928 56 res.extent (by change _ ≤ 3984; decide) (by decide) _
    (caller_region_contains_offset (returnSlots s) (return_slot_valid res) (8 * i + j)
      (by change _ < 56; omega)))

theorem retire_wrapper {adx base rights s t} (res : WrapperResources adx base rights s)
    (output : OutputStatic rights s) (image : loaded (bytes adx) base t)
    (ok : Bool) (pc : t.rip = base + BitVec.ofNat 64 (returnOffset ok)) (live : t.ms = none)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 360#64)
    (saved : KeptSlots s t) (link : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) :
    let u := execute (ReturnLane ok) t
    LinkedReplay (wrapperFamily adx base) rights t (observations (ReturnLane ok) t) u ∧
    CallerABI s u ∧ u.regs.get .rax = (if ok then 0#64 else 10#64) ∧ u.mem = t.mem := by
  have atLink : t.regs.get .rsp + 312#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have target : X86.canonical (t.mem.readSize .q (t.regs.get .rsp + 312#64 + 48#64)) = true := by
    rw [atLink, link]
    exact output.link
  obtain ⟨status, sp, returned, memory, alive⟩ := return_effect ok t live target
  refine ⟨finish_return ok pc image
      res.code live target (read_return_slots res stack), ⟨?_, ?_, ?_, alive⟩, status, memory⟩
  · rwa [atLink] at sp
  · rwa [atLink, link] at returned
  · intro i
    rw [return_saved ok t live target i, stack,
      show s.regs.get .rsp - 360#64 + 312#64 = savedBase s by unfold savedBase; bv_omega]
    have word := frame_saved_word .key s i
    rw [frame_saved_memory] at word
    have low : 8 * (5 - i.val) + 8 ≤ (returnSlots s).bytes := by change _ ≤ 56; omega
    have same := read_word_of_frame (before := pushedMemory s 6) (after := t.mem) (return_slot_valid res)
      (fun p h => by simp only [byteView, Arm64.Memory.ofFn, saved p h]) _ low
    rw [return_slot_base] at same
    exact same.trans word

theorem copy_output_point {adx base rights s t} (res : WrapperResources adx base rights s)
    (output : OutputStatic rights s) (image : loaded (bytes adx) base t)
    (pc : t.rip = base + 73#64) (live : t.ms = none) (stack : t.regs.get .rsp = s.regs.get .rsp - 360#64)
    (dst : t.regs.get .rbp = s.regs.get .rsi) :
    let u := execute outputCopy t
    LinkedReplay (wrapperFamily adx base) rights t (observations outputCopy t) u ∧
      u.rip = base + BitVec.ofNat 64 (returnOffset true) ∧ u.ms = none ∧
      u.regs.get .rsp = s.regs.get .rsp - 360#64 ∧
      callerPoint s u = readPoint (byteView t.mem) (pointSlot s).base ∧
      ∀ p, ¬(callerOutput s).Contains p → u.mem.read p = t.mem.read p := by
  have src : copyRegion (t.regs.get .rsp) 36 = pointSlot s := by unfold copyRegion pointSlot; rw [stack]
  have dest : copyRegion (t.regs.get .rbp) 36 = callerOutput s := by unfold copyRegion callerOutput; rw [dst]
  have srcValid : (pointSlot s).Valid := by
    rw [point_slice]
    exact slice_valid _ _ _ res.extent (by change _ ≤ 3984; decide) (by decide)
  have owned p (hit : (pointSlot s).Contains p) : (fullStack s).Contains p :=
    slice_inside _ _ _ res.extent (by change _ ≤ 3984; decide) (by decide) p (point_slice s ▸ hit)
  have apart p (hit : (pointSlot s).Contains p ∧ (callerOutput s).Contains p) : False :=
    output.apart p ⟨owned p hit.1, hit.2⟩
  obtain ⟨run, copied⟩ := finish_copy pc
    image res.code live
    (src.symm ▸ srcValid) (dest.symm ▸ output.valid) (src.symm ▸ dest.symm ▸ apart)
    (fun p h => res.read p (owned p (src ▸ h))) (fun p h => output.write p (dest ▸ h))
  refine ⟨run, ?_, copied.live, copied.stack.trans stack, ?_, ?_⟩
  · rw [copied.pc, pc, BitVec.add_assoc]
    rfl
  · unfold callerPoint
    rw [copied.memory, dst, stack, BlsG2Uncompress.copy_point_value]
    rfl
  · intro p h
    rw [← Crypto.X86_64.byteView_read (execute outputCopy t).mem, copied.memory, dst,
      ← Crypto.X86_64.byteView_read t.mem]
    exact Crypto.ARM64.Imported.read8_of_cell p
      (Crypto.BlsFp12Conjugate.copied_outside _ _ _ 36 output.valid p h)

#print axioms point_slice
#print axioms flag_slice
#print axioms read_flag_grant
#print axioms return_slot_base
#print axioms return_slot_valid
#print axioms KeptSlots.relay
#print axioms retire_wrapper
#print axioms copy_output_point

end Crypto.BlsG2Decode.X86_64
