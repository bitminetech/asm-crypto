import Proofs.BlsFpPow.RISCVStandardCopyPath

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop)

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

structure CopyWindows (s : CPU) : Prop where
  input : Window (copiedRegion (source s) 6)
  output : Window (copiedRegion (target s) 6)
  read : ∀ p, (copiedRegion (source s) 6).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (copiedRegion (target s) 6).Contains p → s.mem.canWrite p 1 = true
  disjoint : target s = source s ∨ (copiedRegion (target s) 6).Disjoint (copiedRegion (source s) 6)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4300000 in
theorem run_copy_path {base : Addr} (c : Invocation base) (site : CopySite) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (counter : s.reg 7#5 = 6#64)
    (code : Code base s) (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem)
    (data : CopyWindows s) (n : Nat) (fits : n ≤ 6) :
    ∃ events, events.length = 6 * n ∧ Serial base s events (runCopy s n) ∧ Copied s (runCopy s n) n := by
  induction n with
  | zero =>
    exact ⟨[], rfl, .nil _, copy_effect s counter data.output.extent data.input.extent data.disjoint 0 (by decide)⟩
  | succ n ih =>
    obtain ⟨prior, count, before, copied⟩ := ih (by omega)
    let mid := runCopy s n
    have nextPC : mid.pc = base + BitVec.ofNat 64 site.offset := by
      rw [copied.pc, if_neg (by omega : n ≠ 6), pc]
    have inBounds : 8 * n + 8 ≤ 48 := by omega
    have pastRead (p : Addr) (h : (copiedRegion (source s) 6).Contains p) :=
      before.keeps_read p 1 (data.read p h)
    have pastWrite (p : Addr) (h : (copiedRegion (target s) 6).Contains p) : mid.mem.canWrite p 1 = true := by
      rw [mem_write_stable before.keeps_permission]
      exact data.write p h
    have laneRead := data.input.readable _ _ pastRead (8 * n) (by omega) inBounds
    have laneWrite := data.output.writable _ _ pastWrite (8 * n) (by omega) inBounds
    change (Access.read (source s + BitVec.ofNat 64 (8 * n)) .double).permitted mid.mem = true ∧ _ at laneRead
    change (Access.write (target s + BitVec.ofNat 64 (8 * n)) .double).permitted mid.mem = true ∧ _ at laneWrite
    have final := copy_iteration_path c site mid nextPC (before.keeps_own_code code place) (before.keeps_placement place)
      (copied.source.symm ▸ laneRead.1) (copied.destination.symm ▸ laneWrite.1)
      (copied.source.symm ▸ laneRead.2) (copied.destination.symm ▸ laneWrite.2)
    refine ⟨_, ?_, before.append final, copy_effect s counter data.output.extent data.input.extent data.disjoint _ fits⟩
    rw [List.length_append, count]
    have observed : (observations copyLoop mid).length = 6 := rfl
    rw [observed]
    omega

end Crypto.BlsFpPow.RISCV64.Standard
