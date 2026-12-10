import Proofs.BlsFpPow.RISCVStandardFrame
import Proofs.BlsFpPow.RISCVStandardProductGrants
import Proofs.BlsFpPow.RISCVStandardCopyTrace

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop)

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

def slotWords (c s : CPU) (index : Slot) : Words := readLimbs s.mem (slot c index).base

theorem outside_words {base : Addr} {c : Invocation base} {s : CPU} {r : Region}
    (frame : Working c s) (apart : (fullStack c.cpu).Disjoint r) (valid : r.Valid)
    (size : 48 ≤ r.bytes) : readLimbs s.mem r.base = readLimbs c.cpu.mem r.base :=
  (show ReadSame s.mem c.cpu.mem r from fun p h => frame.external p (fun other => apart p ⟨other, h⟩)).limbs valid size

theorem Copied.keeps_slot {base : Addr} (c : Invocation base) {s out : CPU}
    (copy : Copied s out 6) {d i : Slot} (dest : target s = (slot c.cpu d).base)
    (apart : (slot c.cpu d).Disjoint (slot c.cpu i)) : slotWords c.cpu out i = slotWords c.cpu s i := by
  have dstShape : copiedRegion (target s) 6 = slot c.cpu d := by rw [copiedRegion, dest]; rfl
  apply ReadSame.limbs (r := slot c.cpu i) _ (slot_valid c i) (by change 48 ≤ 48; decide)
  intro p hp
  apply Copied.preserves copy (dstShape.symm ▸ slot_valid c d)
  rw [dstShape]
  exact fun h => apart p ⟨h, hp⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem seed_slot_exact {base : Addr} (c : Invocation base) (site : CopySite) {s : CPU} {r : Region} (index : Slot)
    (frame : CallerFrame c s) (srcWindow : Window r) (size : r.bytes = 48)
    (apart : (fullStack c.cpu).Disjoint r)
    (read : ∀ p, r.Contains p → c.cpu.mem.canRead p 1 = true)
    (src : source s = r.base) (dst : target s = (slot c.cpu index).base)
    (count : s.reg 7#5 = 6#64) (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (code : Code base s) (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s (repeatedCopyEvents s.pc (source s) (target s) 6) (runCopy s 6) ∧
      CallerFrame c (runCopy s 6) ∧ Copied s (runCopy s 6) 6 ∧
      slotWords c.cpu (runCopy s 6) index = readLimbs c.cpu.mem r.base := by
  have disjoint : (slot c.cpu index).Disjoint r :=
    fun p h => apart p ⟨slot_in_stack c index h.1, h.2⟩
  have windows := CopyWindows.intro_regions r (slot c.cpu index) size rfl src dst srcWindow (c.slotWindow index)
    (fun p h => frame.work.reads _ _ (read p h))
    (fun p h => frame.work.writable_stack p (slot_in_stack c index h)) (.inr disjoint)
  obtain ⟨run, copied⟩ := run_copy_exact c site s pc count code place windows 6 (by decide)
  refine ⟨run, frame.copied run copied index dst, copied, ?_⟩
  unfold slotWords
  rw [← dst, Copied.words copied, src]
  exact outside_words frame.work apart srcWindow.extent (by omega)

theorem seed_slot {base : Addr} (c : Invocation base) (site : CopySite) {s : CPU} {r : Region} (index : Slot)
    (frame : CallerFrame c s) (srcWindow : Window r) (size : r.bytes = 48)
    (apart : (fullStack c.cpu).Disjoint r)
    (read : ∀ p, r.Contains p → c.cpu.mem.canRead p 1 = true)
    (src : source s = r.base) (dst : target s = (slot c.cpu index).base)
    (count : s.reg 7#5 = 6#64) (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (code : Code base s) (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    ∃ events, events.length = 36 ∧ Serial base s events (runCopy s 6) ∧
      CallerFrame c (runCopy s 6) ∧ Copied s (runCopy s 6) 6 ∧
      slotWords c.cpu (runCopy s 6) index = readLimbs c.cpu.mem r.base := by
  obtain ⟨run, pushed⟩ := seed_slot_exact c site index frame srcWindow size apart read src dst count pc code place
  exact ⟨_, rfl, run, pushed⟩

end Crypto.BlsFpPow.RISCV64.Standard
