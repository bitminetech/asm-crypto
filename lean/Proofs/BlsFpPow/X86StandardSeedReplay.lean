import Proofs.BlsFpPow.X86StandardSeedPointers
import Proofs.BlsFpPow.X86SeedReplay

namespace Crypto.BlsFpPow.X86_64.Standard

open Crypto.BlsFpPow.X86_64 (movingCopy moving_effect word_access static_copy_grants moving_copy_grants)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64
  (DataPermitted execute_append loadWord saveWord load_word_effect save_word_effect)
open Crypto.X25519.Invert.X86_64 (CopyResult copyPrefix copyPrefixWith copy_prefix transfer transfer_effect)
open Crypto.X25519.Mul.X86_64 (writes publicEvents)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)

private def staticPrefix (n : Nat) : List Instr :=
  copyPrefix .rcx .rdx 0 0 (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 3 else 4) n

private theorem static_prefix_pc (s : Cpu) (n : Nat) (live : s.ms = none) :
    (execute (staticPrefix n) s).ms = none ∧
    (execute (staticPrefix n) s).rip = s.rip + BitVec.ofNat 64 (if n = 0 then 0 else 8 * n - 2) := by
  induction n with
  | zero => exact ⟨live, by simp [staticPrefix, copyPrefix, copyPrefixWith, execute]⟩
  | succ n ih =>
    let before := execute (staticPrefix n) s
    let len := if n = 0 then 3 else 4
    let off := BitVec.ofNat 64 (0 + 8 * n)
    let loaded := step (loadWord .rax .rcx off len) before
    rw [staticPrefix, copyPrefix, copyPrefixWith, execute_append]
    change (step (saveWord .rdx off .rax len) loaded).ms = none ∧
      (step (saveWord .rdx off .rax len) loaded).rip = _
    have readEffect := load_word_effect before .rax .rcx off len ih.1
    have ready : loaded.ms = none := (congrArg Cpu.ms readEffect).trans ih.1
    rw [save_word_effect _ _ _ _ _ ready]
    refine ⟨ready, ?_⟩
    change loaded.rip + BitVec.ofNat 64 len = _
    rw [show loaded.rip = _ from congrArg Cpu.rip readEffect, show before.rip = _ from ih.2,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    have length : (if n = 0 then 0 else 8 * n - 2) + (len + len) =
        if n + 1 = 0 then 0 else 8 * (n + 1) - 2 := by
      by_cases empty : n = 0
      · simp [empty, len]
      · simp [len, empty]
        omega
    rw [length]

theorem static_copy_pc (s : Cpu) (live : s.ms = none) :
    (execute staticCopy s).rip = s.rip + 46#64 :=
  (static_prefix_pc s 6 live).2

theorem copy_delta (src dst : Region) (srcSize : src.bytes = 48) (dstSize : dst.bytes = 48)
    (srcValid : src.Valid) (dstValid : dst.Valid) (separate : src.Disjoint dst)
    (i : Nat) (within : i < 6) (j : Fin 8) :
    48 ≤ ((src.base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val) - dst.base).toNat := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let address := src.base + BitVec.ofNat 64 (8 * i + j.val)
  have inside : src.Contains address := caller_region_contains_offset _ srcValid _ (by
    rw [srcSize]
    have := j.isLt
    omega)
  rw [← dstSize]
  exact caller_outside_delta _ dstValid _ (fun clash => separate address ⟨inside, clash⟩)

structure CopiedRegion (s t : Cpu) (src dst : Region) (length : Nat) : Prop where
  memory : t.mem = writes s.mem dst.base (fun i => s.mem.readSize .q (src.base + BitVec.ofNat 64 (8 * i))) 6
  active : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 length
  preserved : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r

theorem copy_static_region_exact {accelerated : Bool} {base : Val} {a : Authority} {s : Cpu} {off : Nat}
    (checked : checkedFragment accelerated off staticCopy = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (code : loaded (instructions accelerated) base s) (rights : CodeAuthority (instructions accelerated) base a)
    (src dst : Region) (srcSize : src.bytes = 48) (dstSize : dst.bytes = 48)
    (srcValid : src.Valid) (dstValid : dst.Valid) (separate : src.Disjoint dst)
    (read : ∀ p, src.Contains p → canonical p = true ∧ a.readable p)
    (write : ∀ p, dst.Contains p → canonical p = true ∧ a.writable p)
    (live : s.ms = none) (source : s.regs.get .rcx = src.base) (target : s.regs.get .rdx = dst.base) :
    WrapperReplay accelerated base a s (publicEvents staticCopy s) (execute staticCopy s) ∧
      CopiedRegion s (execute staticCopy s) src dst 46 := by
  have readWord (i : Nat) (hi : i < 6) : DataPermitted a ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩ := by
    rw [source]
    exact word_access _ _ false _ srcValid (by rw [srcSize]; omega) read
  have writeWord (i : Nat) (hi : i < 6) : DataPermitted a ⟨true, s.regs.get .rdx + BitVec.ofNat 64 (8 * i), 8⟩ := by
    rw [target]
    exact word_access _ _ true _ dstValid (by rw [dstSize]; omega) write
  have value : CopyResult s (execute staticCopy s) .rcx .rdx 0 0 6 := by
    apply copy_prefix _ _ _ _ _ _ _ _ live (by decide) (by decide)
    intro i hi j
    simpa only [Nat.zero_add, BitVec.ofNat_eq_ofNat, BitVec.add_zero, source, target] using
      copy_delta src dst srcSize dstSize srcValid dstValid separate i hi j
  refine ⟨replay_fragment_events checked pc code rights (static_copy_grants live readWord writeWord) value.live,
    ⟨?_, value.live, static_copy_pc s live, fun r hr _ _ => value.regs r hr⟩⟩
  simpa only [Nat.zero_add, BitVec.ofNat_eq_ofNat, BitVec.add_zero, source, target] using value.memory

theorem copy_static_region {accelerated : Bool} {base : Val} {a : Authority} {s : Cpu} {off : Nat}
    (checked : checkedFragment accelerated off staticCopy = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (code : loaded (instructions accelerated) base s) (rights : CodeAuthority (instructions accelerated) base a)
    (src dst : Region) (srcSize : src.bytes = 48) (dstSize : dst.bytes = 48)
    (srcValid : src.Valid) (dstValid : dst.Valid) (separate : src.Disjoint dst)
    (read : ∀ p, src.Contains p → canonical p = true ∧ a.readable p)
    (write : ∀ p, dst.Contains p → canonical p = true ∧ a.writable p)
    (live : s.ms = none) (source : s.regs.get .rcx = src.base) (target : s.regs.get .rdx = dst.base) :
    (∃ events, WrapperReplay accelerated base a s events (execute staticCopy s)) ∧
      CopiedRegion s (execute staticCopy s) src dst 46 := by
  obtain ⟨run, result⟩ := copy_static_region_exact checked pc code rights src dst srcSize dstSize srcValid dstValid separate
    read write live source target
  exact ⟨⟨_, run⟩, result⟩

theorem copy_moving_region_exact {accelerated : Bool} {base : Val} {a : Authority} {s : Cpu} {off : Nat}
    (checked : checkedFragment accelerated off (movingCopy 6) = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (code : loaded (instructions accelerated) base s) (rights : CodeAuthority (instructions accelerated) base a)
    (src dst : Region) (srcSize : src.bytes = 48) (dstSize : dst.bytes = 48)
    (srcValid : src.Valid) (dstValid : dst.Valid) (separate : src.Disjoint dst)
    (read : ∀ p, src.Contains p → canonical p = true ∧ a.readable p)
    (write : ∀ p, dst.Contains p → canonical p = true ∧ a.writable p)
    (live : s.ms = none) (source : s.regs.get .rcx = src.base) (target : s.regs.get .rdx = dst.base) :
    WrapperReplay accelerated base a s (publicEvents (movingCopy 6) s) (execute (movingCopy 6) s) ∧
      CopiedRegion s (execute (movingCopy 6) s) src dst 84 := by
  have readWord (i : Nat) (hi : i < 6) : DataPermitted a ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩ := by
    rw [source]
    exact word_access _ _ _ _ srcValid (by rw [srcSize]; omega) read
  have writeWord (i : Nat) (hi : i < 6) : DataPermitted a ⟨true, s.regs.get .rdx + BitVec.ofNat 64 (8 * i), 8⟩ := by
    rw [target]
    exact word_access _ _ _ _ dstValid (by rw [dstSize]; omega) write
  have value := moving_effect s 6 live (fun i hi j => by
    rw [source, target]
    exact copy_delta src dst srcSize dstSize srcValid dstValid separate i hi j)
  exact ⟨replay_fragment_events checked pc code rights (moving_copy_grants live readWord writeWord) value.live,
    ⟨by simpa only [source, target] using value.memory, value.live, value.pc, value.regs⟩⟩

theorem copy_moving_region {accelerated : Bool} {base : Val} {a : Authority} {s : Cpu} {off : Nat}
    (checked : checkedFragment accelerated off (movingCopy 6) = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (code : loaded (instructions accelerated) base s) (rights : CodeAuthority (instructions accelerated) base a)
    (src dst : Region) (srcSize : src.bytes = 48) (dstSize : dst.bytes = 48)
    (srcValid : src.Valid) (dstValid : dst.Valid) (separate : src.Disjoint dst)
    (read : ∀ p, src.Contains p → canonical p = true ∧ a.readable p)
    (write : ∀ p, dst.Contains p → canonical p = true ∧ a.writable p)
    (live : s.ms = none) (source : s.regs.get .rcx = src.base) (target : s.regs.get .rdx = dst.base) :
    (∃ events, WrapperReplay accelerated base a s events (execute (movingCopy 6) s)) ∧
      CopiedRegion s (execute (movingCopy 6) s) src dst 84 := by
  obtain ⟨run, result⟩ := copy_moving_region_exact checked pc code rights src dst srcSize dstSize srcValid dstValid separate
    read write live source target
  exact ⟨⟨_, run⟩, result⟩

end Crypto.BlsFpPow.X86_64.Standard
