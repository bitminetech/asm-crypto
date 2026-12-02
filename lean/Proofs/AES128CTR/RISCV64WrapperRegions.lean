import Proofs.AES128CTR.RISCV64WrapperData
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.Poly1305.RISCV64 (savedBase savedOffset frameSlotAddress)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)

def wrapperInputRegion (s : CPU) (bytes : Nat) : Region := ⟨s.reg 12#5, bytes⟩
def wrapperOutputRegion (s : CPU) (bytes : Nat) : Region := ⟨s.reg 13#5, bytes⟩
def wrapperFrameRegion (s : CPU) : Region := stackRegion (s.reg 2#5) 816

structure WrapperEntryRegions (s : CPU) (inputExtent outputExtent : Nat) : Prop where
  inputValid : (wrapperInputRegion s inputExtent).Valid
  outputValid : (wrapperOutputRegion s outputExtent).Valid
  inputHeader : 24 ≤ inputExtent
  outputHeader : 8 ≤ outputExtent
  inputAligned : (s.reg 12#5).toNat % 8 = 0
  outputAligned : (s.reg 13#5).toNat % 8 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackAvailable : 816 ≤ (s.reg 2#5).toNat
  inputApart : (wrapperFrameRegion s).Disjoint (wrapperInputRegion s inputExtent)
  outputApart : (wrapperFrameRegion s).Disjoint (wrapperOutputRegion s outputExtent)
  inputRead : ∀ p, (wrapperInputRegion s inputExtent).Contains p → s.mem.canRead p 1 = true
  outputRead : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (wrapperFrameRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (wrapperFrameRegion s).Contains p → s.mem.canWrite p 1 = true

theorem wrapper_frame_base (s : CPU) : (wrapperFrameRegion s).base = wrapperStack s := rfl

private theorem frame_valid {s : CPU} {inputExtent outputExtent : Nat} (r : WrapperEntryRegions s inputExtent outputExtent) :
    (wrapperFrameRegion s).Valid := stackRegion_valid _ _ r.stackAvailable

private theorem address_aligned (p : BitVec 64) (n : Nat) (base : p.toNat % 8 = 0) (offset : n % 8 = 0) :
    (p + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem saved_word_inside_frame (slot : FrameSlot) (member : slot ∈ frameSlots) : 704 + 8 * slot.index + 8 ≤ 816 := by
  have all : frameSlots.all (fun q => decide (q.index < 13)) = true := by decide +kernel
  have small := of_decide_eq_true (List.all_eq_true.mp all slot member)
  omega

theorem wrapper_header_read_of_regions {s : CPU} {inputExtent outputExtent : Nat}
    (r : WrapperEntryRegions s inputExtent outputExtent) : WrapperHeaderRead s := by
  have outside (p : BitVec 64) (h : ¬(wrapperFrameRegion s).Contains p) : 104 ≤ (p - savedBase s).toNat := by
    have frame := caller_outside_delta _ (frame_valid r) p h
    rw [wrapper_frame_base] at frame
    rw [wrapper_saved_base]
    exact Crypto.ARM64.Imported.region_store_delta _ _ _ _ _ (by decide : 704 + 104 ≤ 816) frame
  refine ⟨?_, ?_⟩
  · intro j
    let p := s.reg 12#5 + 16#64 + BitVec.ofNat 64 j.val
    have included := caller_region_contains_offset _ r.inputValid (16 + j.val)
      (by change 16 + j.val < inputExtent; have := j.isLt; have := r.inputHeader; omega)
    have inside : (wrapperInputRegion s inputExtent).Contains p := by
      simpa only [wrapperInputRegion, BitVec.ofNat_add, ← BitVec.add_assoc] using included
    exact outside p (fun frame => r.inputApart p ⟨frame, inside⟩)
  · intro j
    let p := s.reg 13#5 + BitVec.ofNat 64 j.val
    have inside : (wrapperOutputRegion s outputExtent).Contains p :=
      caller_region_contains_offset _ r.outputValid j.val
        (by change j.val < outputExtent; have := j.isLt; have := r.outputHeader; omega)
    exact outside p (fun frame => r.outputApart p ⟨frame, inside⟩)

private theorem frame_aligned {s : CPU} {inputExtent outputExtent : Nat} (r : WrapperEntryRegions s inputExtent outputExtent) :
    (wrapperStack s).toNat % 8 = 0 := by
  have aligned := stackRegion_aligned (s.reg 2#5) 816 r.stackAligned (by decide) r.stackAvailable
  change (wrapperStack s).toNat % 16 = 0 at aligned
  omega

theorem wrapper_prologue_data_of_regions {s : CPU} {inputExtent outputExtent : Nat}
    (r : WrapperEntryRegions s inputExtent outputExtent) : DataGrants (wrapperEnterCode.map Op.core) s := by
  apply wrapper_enter_data
  intro slot member
  have aligned : (wrapperStack s + savedOffset 704 slot).toNat % 8 = 0 := address_aligned _ _ (frame_aligned r) (by omega)
  have writable := caller_region_write s.mem _ (frame_valid r) r.stackWrite (704 + 8 * slot.index) 8
    (saved_word_inside_frame slot member)
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and] using writable

theorem wrapper_reads_data_of_regions {s : CPU} {inputExtent outputExtent : Nat}
    (r : WrapperEntryRegions s inputExtent outputExtent) : DataGrants wrapperReadCode (wrapperEnter s) := by
  obtain ⟨regs, mem, _⟩ := wrapper_enter_effect s
  let opened := wrapperEnter s
  have keep (r : Crypto.RISCV64.Reg) (except : r ≠ 2#5) : opened.reg r = s.reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show opened.regs = _ from regs]
    change (s.put 2#5 (wrapperStack s)).reg r = s.reg r
    rw [Crypto.RISCV64.reg_put, if_neg except]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl
  have count := caller_region_read s.mem _ r.inputValid r.inputRead 16 8 r.inputHeader
  have capacity := caller_region_read s.mem _ r.outputValid r.outputRead 0 8 (by simpa using r.outputHeader)
  have countAlign : (s.reg 12#5 + 16#64).toNat % 8 = 0 := address_aligned _ 16 r.inputAligned (by decide)
  have saved : (wrapperEnter s).mem = wrapperSavedMemory s := mem
  apply wrapper_read_data
  · rw [keep 12#5 (by decide)]
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, countAlign, beq_self_eq_true, Bool.true_and, saved]
    exact writeWords_canRead _ _ _ _ _ _ count
  · rw [keep 13#5 (by decide)]
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, r.outputAligned, beq_self_eq_true, Bool.true_and, saved]
    apply writeWords_canRead
    simpa only [wrapperOutputRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using capacity

theorem wrapper_epilogue_data_of_reads {s before : CPU} {inputExtent outputExtent : Nat}
    (r : WrapperEntryRegions s inputExtent outputExtent) (stack : before.reg 2#5 = wrapperStack s)
    (preserve : ∀ p n, s.mem.canRead p n = true → before.mem.canRead p n = true) :
    DataGrants (wrapperLeaveCode.map Op.core) before := by
  apply wrapper_leave_data
  intro slot member
  unfold frameSlotAddress
  rw [stack]
  have aligned : (wrapperStack s + savedOffset 704 slot).toNat % 8 = 0 := address_aligned _ _ (frame_aligned r) (by omega)
  have readable := caller_region_read s.mem _ (frame_valid r) r.stackRead (704 + 8 * slot.index) 8
    (saved_word_inside_frame slot member)
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and]
  exact preserve _ _ readable

theorem wrapper_epilogue_data_of_regions {s before : CPU} {inputExtent outputExtent : Nat}
    (r : WrapperEntryRegions s inputExtent outputExtent) (stack : before.reg 2#5 = wrapperStack s)
    (saved : before.mem = wrapperSavedMemory s) : DataGrants (wrapperLeaveCode.map Op.core) before :=
  wrapper_epilogue_data_of_reads r stack (fun p n allowed => by rw [saved]; exact writeWords_canRead _ _ _ _ p n allowed)

end Crypto.AES128CTR.RISCV64
