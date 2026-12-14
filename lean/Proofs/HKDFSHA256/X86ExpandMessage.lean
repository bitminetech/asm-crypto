import Proofs.HKDFSHA256.X86ExpandHeader
import Proofs.HKDFSHA256.InnerMemory
import Proofs.HMACSHA256.X86PadTrace

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline EthLib.Cryptography.Hash
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords_byte writeWords_outside maskedByte)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution ReadWord WriteWord rangeEvents
  PadSite pad_site_prefix pad_site_ready pad_site_facts linked_ready_range_executes localBodies decodeRange)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure PadPosition (base : Val) (b : ExpandBuffers) (s head out : Cpu) (i : Nat) : Prop where
  pc : out.rip = routineAddress base expand + 0x11f#64
  live : out.ms = none
  df : out.flags.df = false
  sp : out.regs.get .rsp = localStack s
  destination : out.regs.get .rdi = (iterationPad b i).base
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rdi → out.regs.get r = head.regs.get r

theorem ExpandLocalCall.place_pad {base au s b prk info length i head header events hObs pre}
    (c : ExpandLocalCall base au s b prk info length extra textRegion) (room : ExpandRoom b info length)
    (loadedAt : expand.Loaded (routineAddress base expand) pre.mem.read)
    (prior : LinkedExecution base au pre events header) (inv : LoopInvariant base b s head prk info length i)
    (built : HeaderResult base b head header info i hObs) :
    ∃ out obs, LinkedExecution base au header obs out ∧ PadPosition base b s head out i ∧
      MemoryFrame (iterationPrevious b i).Contains (byteView header.mem) (byteView out.mem) ∧
      (∀ j : Fin (Hkdf.block prk.bytes info.bytes i).size,
        out.mem.read (b.scratch.base + 96#64 + BitVec.ofNat 64 j.val) = (Hkdf.block prk.bytes info.bytes i)[j.val]!.toBitVec) ∧
      obs = (if i = 0 then rangeEvents firstPadCode header else rangeEvents previousCode header) := by
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have loaded := prior.keeps_routine expand loadedAt (fun j hj => (c.text j hj).2.2)
  have scratch := (built.kept .r12 (by first | decide | omega)).trans inv.scratch
  have sp := (built.kept .rsp (by first | decide | omega)).trans inv.sp
  by_cases first : i = 0
  · let out := firstPadState header
    have loc : header.rip = routineAddress base expand + 0xd9#64 := by simpa only [if_pos first] using built.pc
    have ran := first_pad_fetched header loc built.live built.df loaded c.text
    have pc : out.rip = routineAddress base expand + 0x11f#64 := by
      change header.rip + 70#64 = _
      rw [loc, BitVec.add_assoc]
      rfl
    have kept (r : GPR) (a : r ≠ .rax) (d : r ≠ .rdi) : out.regs.get r = head.regs.get r :=
      (Regs.get_set_ne _ _ _ _ d.symm).trans (built.kept r a)
    have dest : out.regs.get .rdi = (iterationPad b i).base := by
      simp only [out, firstPadState, Regs.get_set_same, scratch, iterationPad, iterationPadOffset, if_pos first, regionSlice]
    refine ⟨out, _, ran, ⟨pc, built.live, built.df, (kept .rsp (by first | decide | omega) (by first | decide | omega)).trans inv.sp, dest, kept⟩,
      fun _ _ => rfl, ?_, by simp only [if_pos first]⟩
    intro j
    have small : j.val < (if i = 0 then 0 else 32) := previous_size _ _ _ ▸ j.isLt
    rw [if_pos first] at small
    omega
  · let out := previousState header
    let dest := regionSlice b.scratch 96 32
    have loc : header.rip = routineAddress base expand + 0xf2#64 := by simpa only [if_neg first] using built.pc
    have destValid : dest.Valid := regionSlice_valid _ _ _ c.valid.scratch (by first | decide | omega)
    have destIn (p : Val) : dest.Contains p → b.scratch.Contains p :=
      regionSlice_inside _ _ _ c.valid.scratch (by first | decide | omega) p
    have addr : (regionSlice b.stack (extra + 72) 32).base = localStack s + 64#64 := by
      have eq := congrArg Region.base ((c.top_slice 72 32 (by decide)))
      rw [eq]
      simp only [localStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have stackAt (j : Fin 32) : b.stack.Contains (localStack s + 64#64 + BitVec.ofNat 64 j.val) := by
      rw [← addr]
      exact c.stack_inside (extra + 72) 32 (by first | decide | omega)
        (caller_region_contains_offset _ (c.slice_valid (extra + 72) 32 (by first | decide | omega)) j.val j.isLt)
    have apart (j : Fin 32) : ¬ dest.Contains (header.regs.get .rsp + 64#64 + BitVec.ofNat 64 j.val) := by
      rw [sp]
      exact fun hit => c.valid.stackScratch _ ⟨stackAt j, destIn _ hit⟩
    have reads (j : Fin 4) : ReadWord au (header.regs.get .rsp + BitVec.ofNat 64 (64 + 8 * j.val)) := by
      intro k hk
      have z := j.isLt
      have h : k < 8 := hk
      have on := stackAt ⟨8 * j.val + k, by omega⟩
      simpa only [sp, BitVec.ofNat_add, BitVec.add_assoc] using
        (And.intro (c.stack_canonical on) (c.readableStack _ on))
    have writes (j : Fin 4) : WriteWord au (header.regs.get .r12 + BitVec.ofNat 64 (96 + 8 * j.val)) := by
      rw [scratch]
      exact c.scratch_word _ (by have := j.isLt; omega)
    obtain ⟨pc, live, df, ptr, kept, payload, frame⟩ :=
      previous_effect header dest destValid rfl (by rw [scratch]; rfl) apart built.live
    have nextPC : out.rip = routineAddress base expand + 0x11f#64 := by
      rw [show out.rip = header.rip + 45#64 from pc, loc, BitVec.add_assoc]
      rfl
    have after (r : GPR) (a : r ≠ .rax) (d : r ≠ .rdi) : out.regs.get r = head.regs.get r :=
      (kept r a d).trans (built.kept r a)
    refine ⟨out, _, previous_fetched header loc built.live built.df loaded c.text reads writes,
      ⟨nextPC, live.trans built.live, df.trans built.df, (after .rsp (by first | decide | omega) (by first | decide | omega)).trans inv.sp, ?_, after⟩,
      ?_, ?_, by simp only [if_neg first]⟩
    · rw [show out.regs.get .rdi = _ from ptr, scratch]
      simp only [iterationPad, iterationPadOffset, if_neg first, regionSlice]
    · simpa only [iterationPrevious, if_neg first] using frame
    · intro j
      have size : (Hkdf.block prk.bytes info.bytes i).size = 32 := by rw [previous_size, if_neg first]
      let k : Fin 32 := ⟨j.val, size ▸ j.isLt⟩
      have wrote := payload k
      rw [sp] at wrote
      refine wrote.trans ((built.cells.frame.read8 ?_).trans (inv.previousAt j))
      intro hit
      exact c.valid.stackScratch _ ⟨stackAt k, hit.elim
        (regionSlice_inside _ _ _ c.valid.scratch (by first | decide | omega) _) (regionSlice_inside _ _ _ c.valid.scratch (by first | decide | omega) _)⟩

theorem ExpandCall.place_pad {base au s b prk info length i head header events hObs}
    (c : ExpandCall base au s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base au s events header) (inv : LoopInvariant base b s head prk info length i)
    (built : HeaderResult base b head header info i hObs) :
    ∃ out obs, LinkedExecution base au header obs out ∧ PadPosition base b s head out i ∧
      MemoryFrame (iterationPrevious b i).Contains (byteView header.mem) (byteView out.mem) ∧
      (∀ j : Fin (Hkdf.block prk.bytes info.bytes i).size,
        out.mem.read (b.scratch.base + 96#64 + BitVec.ofNat 64 j.val) = (Hkdf.block prk.bytes info.bytes i)[j.val]!.toBitVec) ∧
      obs = (if i = 0 then rangeEvents firstPadCode header else rangeEvents previousCode header) :=
  c.toExpandLocalCall.place_pad room c.loaded prior inv built

structure MessageReady (base : Val) (b : ExpandBuffers) (s head out : Cpu) (prk info : ByteList) (i : Nat) : Prop where
  pc : out.rip = routineAddress base expand + 0x187#64
  live : out.ms = none
  df : out.flags.df = false
  sp : out.regs.get .rsp = localStack s
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rdi → r ≠ .r8 → out.regs.get r = head.regs.get r
  encoded : EncodedByteList (byteView out.mem) (b.scratch.base + 8#64) (hkdfBlockInner prk info i b.scratch.bytes)
  frame : MemoryFrame (InnerWrites b info i) (byteView head.mem) (byteView out.mem)

structure InnerTrace (base : Val) (b : ExpandBuffers) (s head : Cpu) (info : ByteList)
    (i : Nat) (obs : List Event) : Prop where
  shape : obs = ((rangeEvents loopCode head ++ rangeEvents tagCode (loopState head)) ++
      rangeEvents (headerCode (decide (i = 0))) (tagState (loopState head))) ++
    (if i = 0 then rangeEvents firstPadCode (headerState (tagState (loopState head)) true)
      else rangeEvents previousCode (headerState (tagState (loopState head)) false)) ++
    [(routineAddress base expand + 0x11f#64, maskCode[0]!, [])] ++
    PadSite.hkdf.events (routineAddress base expand + 0x129#64) (localStack s) (iterationPad b i).base 8

theorem ExpandLocalCall.write_inner {base au s b prk info length i head events pre}
    (c : ExpandLocalCall base au s b prk info length extra textRegion) (room : ExpandRoom b info length)
    (loadedAt : expand.Loaded (routineAddress base expand) pre.mem.read)
    (prior : LinkedExecution base au pre events head) (inv : LoopInvariant base b s head prk info length i)
    (more : i < hkdfBlockCount length) :
    ∃ out obs, LinkedExecution base au head obs out ∧ MessageReady base b s head out prk info i ∧
      InnerTrace base b s head info i obs := by
  obtain ⟨header, hObs, hRun, built⟩ := c.prepare_header room loadedAt prior inv more
  obtain ⟨addressed, aObs, aRun, place, prevFrame, previous, aShape⟩ :=
    c.place_pad room loadedAt (prior.append hRun) inv built
  let through := (prior.append hRun).append aRun
  let start := maskState addressed
  let pad := iterationPad b i
  let out := X86.run (PadSite.hkdf.code 8) start
  have setMask := mask_fetched addressed place.pc place.live place.df
    (through.keeps_routine expand loadedAt (fun j hj => (c.text j hj).2.2)) c.text
  have cert := through.append setMask
  have pc : start.rip = routineAddress base expand + 0x129#64 := by
    change addressed.rip + 10#64 = _
    rw [place.pc, BitVec.add_assoc]
    rfl
  have source : start.regs.get PadSite.hkdf.source = localStack s := place.sp
  have dest : PadSite.hkdf.destination start = pad.base := by
    simp (config := {decide := true}) only [PadSite.destination, PadSite.dest, PadSite.offset, maskState, start,
      Regs.get_set_ne, BitVec.add_zero, place.destination, pad]
  have mask : start.regs.get .r8 = 0x3636363636363636#64 := by
    change (addressed.regs.set .r8 0x3636363636363636#64).get .r8 = _
    exact Regs.get_set_same _ _ _
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have padFit : iterationPadOffset i + 64 ≤ 128 := by unfold iterationPadOffset; split <;> decide
  have fit : iterationPadOffset i + 64 ≤ b.scratch.bytes := by omega
  have valid : pad.Valid := regionSlice_valid _ _ _ c.valid.scratch fit
  have inside (p : Val) : pad.Contains p → b.scratch.Contains p := regionSlice_inside _ _ _ c.valid.scratch fit p
  have keyIn (j : Fin 64) : b.stack.Contains (localStack s + BitVec.ofNat 64 j.val) := by
    have addr : (regionSlice b.stack (extra + 8) 64).base = localStack s := congrArg Region.base ((c.top_slice 8 64 (by decide)))
    rw [← addr]
    exact c.stack_inside (extra + 8) 64 (by first | decide | omega)
      (caller_region_contains_offset _ (c.slice_valid (extra + 8) 64 (by first | decide | omega)) j.val j.isLt)
  have apart (j : Fin 64) : 64 ≤ (start.regs.get PadSite.hkdf.source + BitVec.ofNat 64 j.val -
      PadSite.hkdf.destination start).toNat := by
    rw [source, dest]
    exact caller_outside_delta pad valid _ (fun h => c.valid.stackScratch _ ⟨keyIn j, inside _ h⟩)
  have dec : decodeRange expand 0x129 24 = some (PadSite.hkdf.code 8) := by decide +kernel
  have granted := pad_site_ready .hkdf expand 0x129 base start au dec (by decide +kernel) (by decide +kernel)
    place.live place.df apart pc (fun j hj => ⟨(c.text j hj).1, (c.text j hj).2.1⟩)
    (by
      rw [source]
      intro j hj
      have on := keyIn ⟨j, hj⟩
      exact ⟨c.stack_canonical on, c.readableStack _ on⟩)
    (by
      rw [dest]
      intro j hj
      have on := inside _ (caller_region_contains_offset pad valid j hj)
      exact ⟨c.canonicalBuffers _ (.inr (.inl on)), c.writableScratch _ on⟩)
  have padRun := linked_ready_range_executes expand base au 0x129 start (PadSite.hkdf.code 8)
    (by simp [localBodies]) (cert.keeps_routine expand loadedAt (fun j hj => (c.text j hj).2.2))
    (fun j hj => (c.text j hj).2.2) granted
  have p := pad_site_prefix start .hkdf 8 place.live (by first | decide | omega) apart
  have padFrame : MemoryFrame pad.Contains (byteView addressed.mem) (byteView out.mem) := by
    intro a off
    rw [show byteView out.mem = _ from p.memory]
    apply writeWords_outside
    rw [dest]
    exact caller_outside_delta pad valid a off
  have throughMemory := built.cells.frame.append prevFrame
  have ipadAt (j : Fin 64) : out.mem.read (pad.base + BitVec.ofNat 64 j.val) =
      (Hmac.xorPad (Hmac.blockKey prk.bytes) Hmac.IPAD)[j.val]!.toBitVec := by
    let lane : Fin 8 := ⟨j.val % 8, Nat.mod_lt _ (by first | decide | omega)⟩
    have w : j.val / 8 < 8 := by have := j.isLt; omega
    have n : 8 * (j.val / 8) + lane.val = j.val := by dsimp [lane]; omega
    have wrote := writeWords_byte (byteView start.mem) (PadSite.hkdf.destination start)
      (PadSite.hkdf.wordValue start) 8 (j.val / 8) lane w (by first | decide | omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, n] at wrote
    have away : ¬ (((iterationCounter b info).Contains (localStack s + BitVec.ofNat 64 j.val) ∨
        (iterationHeader b).Contains (localStack s + BitVec.ofNat 64 j.val)) ∨
        (iterationPrevious b i).Contains (localStack s + BitVec.ofNat 64 j.val)) := by
      intro hit
      apply c.valid.stackScratch _ ⟨keyIn j, ?_⟩
      have prevBound : (if i = 0 then 0 else 32) ≤ 32 := by split <;> decide
      rcases hit with (count | header) | previous
      · exact regionSlice_inside _ _ _ c.valid.scratch (by first | decide | omega) _ count
      · exact regionSlice_inside _ _ _ c.valid.scratch (by first | decide | omega) _ header
      · exact regionSlice_inside _ _ _ c.valid.scratch (by first | decide | omega) _ previous
    have key : (byteView start.mem).read8 (localStack s + BitVec.ofNat 64 j.val) = (hmacKey prk)[j.val].toBitVec :=
      (throughMemory.read8 away).trans (inv.keyAt j)
    have word : (PadSite.hkdf.wordValue start (j.val / 8)).extractLsb' (8 * lane.val) 8 =
        (hmacKey prk)[j.val].toBitVec ^^^ (0x3636363636363636#64).extractLsb' (8 * lane.val) 8 := by
      unfold PadSite.wordValue
      rw [byteView_read64, maskedByte, source, mask, BitVec.add_assoc, ← BitVec.ofNat_add, n, key]
    have padded : (hmacKey prk)[j.val].toBitVec ^^^
        (0x3636363636363636#64).extractLsb' (8 * lane.val) 8 =
          (Hmac.xorPad (Hmac.blockKey prk.bytes) Hmac.IPAD)[j.val]!.toBitVec :=
      ipad_key_byte prk j
    change (byteView out.mem).read8 _ = _
    rw [← dest, show byteView out.mem = _ from p.memory]
    exact wrote.trans (word.trans padded)
  obtain ⟨encoding, frame⟩ := encode_written_message c.valid room built.cells.frame built.cells.offset built.cells.count
    built.cells.tag prevFrame previous padFrame ipadAt ((byteView_read64 _ _).symm.trans inv.innerSize) inv.infoAt
  have finalPC : out.rip = routineAddress base expand + 0x187#64 := by
    rw [show out.rip = start.rip + 94#64 from p.pc, pc, BitVec.add_assoc]
    rfl
  have keep (r : GPR) (a : r ≠ .rax) (d : r ≠ .rdi) (m : r ≠ .r8) : out.regs.get r = head.regs.get r :=
    (p.regs r a).trans ((Regs.get_set_ne _ _ _ _ m.symm).trans (place.kept r a d))
  refine ⟨out, _, ((hRun.append aRun).append setMask).append padRun,
    ⟨finalPC, p.live, p.direction.trans place.df, (keep .rsp (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans inv.sp,
      keep, encoding, frame⟩, ⟨?_⟩⟩
  have padObs := (pad_site_facts .hkdf 8 start place.live place.df (by first | decide | omega) apart).2.2
  have ptr : start.regs.get PadSite.hkdf.dest = pad.base := place.destination
  have maskObs : rangeEvents maskCode addressed = [(routineAddress base expand + 0x11f#64, maskCode[0]!, [])] := by
    change [(addressed.rip, _, _)] = _
    rw [place.pc]
    rfl
  rw [built.shape, aShape, padObs, pc, source, ptr, maskObs]
  rw [built.effect]
  simp only [List.append_assoc]
  by_cases first : i = 0
  · simp only [pad, first, decide_true, if_true]
  · simp only [pad, if_neg first, decide_eq_false_iff_not.mpr first]

theorem ExpandCall.write_inner {base au s b prk info length i head events}
    (c : ExpandCall base au s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base au s events head) (inv : LoopInvariant base b s head prk info length i)
    (more : i < hkdfBlockCount length) :
    ∃ out obs, LinkedExecution base au head obs out ∧ MessageReady base b s head out prk info i ∧
      InnerTrace base b s head info i obs :=
  c.toExpandLocalCall.write_inner room c.loaded prior inv more

end Crypto.HKDFSHA256.X86_64
