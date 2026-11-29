import Proofs.HKDFSHA256.RISCV64ExpandPrevious
import Proofs.HKDFSHA256.InnerMemory
import Proofs.HMACSHA256.RISCV64PadTrace

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference EthLib.Cryptography.Hash
open Crypto.ARM64.Imported (caller_region_write caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (routineAddress ProgramExecution runOps runOpsEvents pad_code_effect pad_code_events padEvents)

set_option maxRecDepth 8192
set_option maxHeartbeats 5900000

structure PadPosition (base : Addr) (b : ExpandBuffers) (s head out : CPU) (prk info : ByteList)
    (iteration : Nat) : Prop where
  pc : out.pc = routineAddress base expand + 0x126#64
  sp : out.reg 2#5 = localStack s
  ptr : out.reg 29#5 = (iterationPad b iteration).base
  kept : ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 29 → out.reg r = head.reg r

theorem ExpandCall.place_pad {base s b prk info length head header events iteration headerObs}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : ProgramExecution base s events header) (inv : LoopInvariant base b s head prk info length iteration)
    (built : HeaderState base b head header info iteration headerObs) :
    ∃ out obs, ProgramExecution base header obs out ∧ obs.length ≤ 9 ∧
      PadPosition base b s head out prk info iteration ∧
      MemoryFrame (iterationPrevious b iteration).Contains header.mem out.mem ∧
      (∀ i : Fin (Hkdf.block prk.bytes info.bytes iteration).size,
        out.mem.read8 (b.scratch.base + 96#64 + BitVec.ofNat 64 i.val) =
          (Hkdf.block prk.bytes info.bytes iteration)[i.val]!.toBitVec) ∧
      obs = (if iteration = 0 then [] else runOpsEvents previousCode header) := by
  by_cases first : iteration = 0
  · refine ⟨header, [], .nil _, by decide, ⟨?_, ?_, ?_, built.kept⟩,
      (fun _ _ => rfl), ?_, by simp only [first, if_true]⟩
    · simpa only [first, if_true] using built.pc
    · exact (built.kept _ (by decide) (by decide) (by decide)).trans inv.sp
    · simpa [iterationPad, iterationPadOffset, first, regionSlice] using built.padDest first
    · intro i
      have impossible : i.val < (if iteration = 0 then 0 else 32) := previous_size _ _ _ ▸ i.isLt
      rw [if_pos first] at impossible
      omega
  · obtain ⟨out, obs, run, steps, pc, kept, ptr, payload, frame, shape, _⟩ :=
      c.copy_previous room prior inv built first
    have regs (r : Reg) (no5 : r ≠ 5) (no6 : r ≠ 6) (no29 : r ≠ 29) : out.reg r = head.reg r :=
      (kept r no5 no29).trans (built.kept r no5 no6 no29)
    refine ⟨out, obs, run, steps.le, ⟨pc, (regs _ (by decide) (by decide) (by decide)).trans inv.sp, ?_, regs⟩,
      ?_, ?_, by simpa only [if_neg first] using shape⟩
    · simpa [iterationPad, iterationPadOffset, first, regionSlice] using ptr
    · simpa only [iterationPrevious, if_neg first] using frame
    · intro i
      have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
      have size : (Hkdf.block prk.bytes info.bytes iteration).size = 32 := by
        rw [previous_size, if_neg first]
      let j : Fin 32 := ⟨i.val, size ▸ i.isLt⟩
      have belongs : b.stack.Contains (localStack s + 64#64 + BitVec.ofNat 64 j.val) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact c.local_contains (64 + j.val) (by have := j.isLt; omega)
      refine (payload j).trans ((built.frame.read8 ?_).trans (inv.previousAt i))
      intro hit
      exact c.valid.stackScratch _ ⟨belongs,
        hit.elim (regionSlice_inside _ _ _ c.valid.scratch (by omega) _)
          (regionSlice_inside _ _ _ c.valid.scratch (by omega) _)⟩

structure MessageReady (base : Addr) (b : ExpandBuffers) (s head out : CPU) (prk info : ByteList)
    (iteration : Nat) : Prop where
  pc : out.pc = routineAddress base expand + 0x176#64
  sp : out.reg 2#5 = localStack s
  kept : ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 29 → r ≠ 31 → out.reg r = head.reg r
  encoded : EncodedByteList out.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info iteration b.scratch.bytes)
  frame : MemoryFrame (InnerWrites b info iteration) head.mem out.mem

structure InnerObservations (base : Addr) (b : ExpandBuffers) (s head : CPU) (info : ByteList)
    (iteration : Nat) (events : List (List Access)) : Prop where
  shape : events = (runOpsEvents loopCode head ++ runOpsEvents tagCode (loopState head)) ++
    runOpsEvents (if iteration = 0 then firstHeaderCode else laterHeaderCode) (tagState (loopState head)) ++
    (if iteration = 0 then [] else runOpsEvents previousCode (headerState (tagState (loopState head)) false)) ++
    padEvents 2 (routineAddress base expand + 0x126#64) (localStack s) (iterationPad b iteration).base 8

theorem ExpandCall.write_inner {base s b prk info length head events iteration}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : ProgramExecution base s events head) (inv : LoopInvariant base b s head prk info length iteration)
    (more : iteration < hkdfBlockCount length) :
    ∃ out obs, ProgramExecution base head obs out ∧ obs.length ≤ 45 ∧
      MessageReady base b s head out prk info iteration ∧ InnerObservations base b s head info iteration obs := by
  obtain ⟨header, e₁, front, steps₁, built⟩ := c.prepare_header room prior inv more
  obtain ⟨start, e₂, middle, steps₂, position, previousFrame, previous, shape₂⟩ :=
    c.place_pad room (prior.append front) inv built
  let pad := iterationPad b iteration
  let out := runOps expandPadCode start
  let through := (prior.append front).append middle
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have startFit : iterationPadOffset iteration + 64 ≤ 128 := by
    unfold iterationPadOffset
    split <;> decide
  have valid : pad.Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
  have inside (p : Addr) : pad.Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p
  have align : pad.base.toNat % 8 = 0 := by
    have h : iterationPadOffset iteration % 8 = 0 := by unfold iterationPadOffset; split <;> decide
    change (b.scratch.base + BitVec.ofNat 64 (iterationPadOffset iteration)).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.scratchAligned,
      BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), h]
  have prkRead := (through.permissions _ _).2 (c.local_grants 0 64 (by decide)).1
  have padWrite : start.mem.canWrite pad.base 64 = true :=
    write_subrange (((through.permissions _ _).1).trans c.scratchWrite) (by omega)
  have padRun := pad_fetched base start position.pc (c.code.preserved through) (position.sp.symm ▸ c.local_alignment)
    (position.ptr.symm ▸ align) (by change Arm64.Memory.canRead start.mem (start.reg 2#5) 64 = true; rw [position.sp]; simpa only [BitVec.add_zero] using prkRead)
    (by change Arm64.Memory.canWrite start.mem (start.reg 29#5) 64 = true; rw [position.ptr]; exact padWrite)
  have keyInside (i : Fin 64) : b.stack.Contains (localStack s + BitVec.ofNat 64 i.val) :=
    c.local_contains _ (by have := i.isLt; omega)
  have separation (i : Fin 64) : 64 ≤ (start.reg 2#5 + BitVec.ofNat 64 i.val - start.reg 29#5).toNat := by
    rw [position.sp, position.ptr]
    exact caller_outside_delta pad valid _ (fun h => c.valid.stackScratch _ ⟨keyInside i, inside _ h⟩)
  obtain ⟨padBytes, writes, registers, pc, _, _⟩ :=
    pad_code_effect start 2#5 26#5 2 (by decide) (by decide) separation
  have padding : MemoryFrame pad.Contains start.mem out.mem :=
    fun p h => writes p (by rw [position.ptr]; exact caller_outside_delta pad valid _ h)
  have now : out.pc = routineAddress base expand + 0x176#64 := by
    change (runOps expandPadCode start).pc = _
    rw [show (runOps expandPadCode start).pc = start.pc + 80#64 from pc, position.pc, BitVec.add_assoc]
    rfl
  have readyFrame := built.frame.append previousFrame
  have padded (i : Fin 64) :
      out.mem.read8 (pad.base + BitVec.ofNat 64 i.val) =
        (Hmac.xorPad (Hmac.blockKey prk.bytes) Hmac.IPAD)[i.val]!.toBitVec := by
    have atByte := padBytes i
    have mask : start.reg 26#5 = 0x3636363636363636#64 :=
      (position.kept _ (by decide) (by decide) (by decide)).trans inv.ipad
    rw [position.sp, position.ptr, mask] at atByte
    have keyKeep : ¬ (HeadersFrame b info (localStack s + BitVec.ofNat 64 i.val) ∨
        (iterationPrevious b iteration).Contains (localStack s + BitVec.ofNat 64 i.val)) := by
      intro h
      apply c.valid.stackScratch _ ⟨keyInside i, ?_⟩
      have count : (if iteration = 0 then 0 else 32) ≤ 32 := by split <;> decide
      rcases h with (a | a) | a
      · exact regionSlice_inside _ _ _ c.valid.scratch (by omega) _ a
      · exact regionSlice_inside _ _ _ c.valid.scratch (by omega) _ a
      · exact regionSlice_inside _ _ _ c.valid.scratch (by omega) _ a
    rw [readyFrame.read8 keyKeep, inv.keyAt i] at atByte
    exact atByte.trans (ipad_key_byte prk i)
  obtain ⟨encoded, frame⟩ := encode_written_message c.valid room built.frame built.offset built.count
    built.tag previousFrame previous padding padded inv.innerSize inv.infoAt
  have n : (runOpsEvents expandPadCode start).length = 24 := rfl
  have kept (r : Reg) (a : r ≠ 5) (b' : r ≠ 6) (d : r ≠ 29) (e : r ≠ 31) : out.reg r = head.reg r :=
    (registers r e).trans (position.kept r a b' d)
  refine ⟨out, _, (front.append middle).append padRun, ?_,
    ⟨now, (registers _ (by decide)).trans position.sp, kept, encoded, frame⟩, ⟨?_⟩⟩
  · rw [List.length_append, List.length_append, n]
    omega
  · have padShape := pad_code_events start 2#5 2 8 (by decide) 26#5
    change runOpsEvents expandPadCode start = _ at padShape
    rw [built.shape, shape₂, padShape, position.sp, position.ptr, position.pc]
    have exactHeader : header = headerState (tagState (loopState head)) (decide (iteration = 0)) := built.effect
    by_cases first : iteration = 0
    · simp only [first, if_true]
    · simp only [if_neg first]
      rw [exactHeader]
      simp only [decide_eq_false_iff_not.mpr first]

end Crypto.HKDFSHA256.RISCV64
