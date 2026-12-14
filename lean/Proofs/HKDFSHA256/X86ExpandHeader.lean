import Proofs.HKDFSHA256.X86ExpandPrevious
import Proofs.HKDFSHA256.X86ExpandSeed
import Proofs.HKDFSHA256.HeaderMemory

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution ReadWord WriteWord rangeEvents)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ExpandLocalCall.progress_read {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    ReadWord au (progressCell s) := by
  intro i hi
  have on : (regionSlice b.stack (extra + 104) 8).Contains (progressCell s + BitVec.ofNat 64 i) := by
    rw [c.progress_slice]
    exact caller_region_contains_offset _ (c.progress_slice ▸ c.slice_valid (extra + 104) 8 (by first | decide | omega)) i hi
  have stack := c.stack_inside (extra + 104) 8 (by first | decide | omega) on
  exact ⟨c.stack_canonical stack, c.readableStack _ stack⟩

theorem ExpandLocalCall.scratch_word {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion)
    (off : Nat) (fits : off + 8 ≤ b.scratch.bytes) : WriteWord au (b.scratch.base + BitVec.ofNat 64 off) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have on := caller_region_contains_offset _ c.valid.scratch (off + i) (by change i < 8 at hi; omega)
  exact ⟨c.canonicalBuffers _ (.inr (.inl on)), c.writableScratch _ on⟩

theorem LoopInvariant.guard_path {base b s head prk info length i}
    (inv : LoopInvariant base b s head prk info length i) (room : ExpandRoom b info length)
    (within : i ≤ hkdfBlockCount length) :
    (loopState head).rip = routineAddress base expand + (if i < hkdfBlockCount length then 0xb5#64 else 0x1cb#64) := by
  have lengthBound : length ≤ 8160 := room.lengthBound
  have countBound := hkdfBlockCount_bound length room.lengthBound
  change head.rip + (if (head.regs.get .r14).toNat ≤ (head.mem.readSize .q (head.regs.get .rsp + 96#64)).toNat
    then 289#64 else 11#64) = _
  rw [inv.sp, show localStack s + 96#64 = progressCell s from rfl, inv.produced, inv.lengthValue, inv.pc,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : length < 2 ^ 64)]
  by_cases more : i < hkdfBlockCount length
  · rw [if_pos more, if_neg (Nat.not_le.mpr ((hkdfMoreBlocks length i).mpr more)), BitVec.add_assoc]
    rfl
  · have done : length ≤ 32 * i := Nat.le_of_not_gt (fun h => more ((hkdfMoreBlocks length i).mp h))
    rw [if_neg more, if_pos done, BitVec.add_assoc]
    rfl

structure HeaderResult (base : Val) (b : ExpandBuffers) (head out : Cpu) (info : ByteList)
    (i : Nat) (events : List Event) : Prop where
  pc : out.rip = routineAddress base expand + (if i = 0 then 0xd9#64 else 0xf2#64)
  live : out.ms = none
  df : out.flags.df = false
  kept : ∀ r : GPR, r ≠ .rax → out.regs.get r = head.regs.get r
  cells : HeaderCells b info i (byteView head.mem) (byteView out.mem)
  effect : out = headerState (tagState (loopState head)) (decide (i = 0))
  shape : events = (rangeEvents loopCode head ++ rangeEvents tagCode (loopState head)) ++
    rangeEvents (headerCode (decide (i = 0))) (tagState (loopState head))

private theorem header_length (info : ByteList) (i : Nat) :
    BitVec.ofNat 64 info.bytes.size + (if decide (i = 0) then 65#64 else 97#64) = headerCount info i := by
  by_cases initial : i = 0
  · have total : 64 + ((if i = 0 then 0 else 32) + info.bytes.size + 1) = info.bytes.size + 65 := by
      rw [if_pos initial]
      omega
    rw [headerCount, total, BitVec.ofNat_add, if_pos (decide_eq_true initial)]
  · have total : 64 + ((if i = 0 then 0 else 32) + info.bytes.size + 1) = info.bytes.size + 97 := by
      rw [if_neg initial]
      omega
    rw [headerCount, total, BitVec.ofNat_add, if_neg (fun h => initial (of_decide_eq_true h))]

private theorem header_contents (tagged head : Cpu) (b : ExpandBuffers) (info : ByteList) (i : Nat)
    (scratch : tagged.regs.get .r12 = b.scratch.base)
    (count : tagged.regs.get .rbx = BitVec.ofNat 64 info.bytes.size)
    (tag : byteView tagged.mem = headerTag b info i (byteView head.mem)) :
    byteView (headerState tagged (decide (i = 0))).mem = writtenHeaders b info i (byteView head.mem) := by
  have off : (if decide (i = 0) then 56#64 else 24#64) = headerOffset i := by
    by_cases initial : i = 0 <;> simp only [headerOffset, initial, decide_true, decide_false, Bool.false_eq_true, if_true, if_false]
  unfold headerState writtenHeaders
  dsimp only
  rw [byteView_write64, byteView_write64, scratch, count, off, header_length, tag]

theorem ExpandLocalCall.prepare_header {base au s b prk info length i head events pre}
    (c : ExpandLocalCall base au s b prk info length extra textRegion) (room : ExpandRoom b info length)
    (loadedAt : expand.Loaded (routineAddress base expand) pre.mem.read)
    (prior : LinkedExecution base au pre events head) (inv : LoopInvariant base b s head prk info length i)
    (more : i < hkdfBlockCount length) :
    ∃ out obs, LinkedExecution base au head obs out ∧ HeaderResult base b head out info i obs := by
  let opened := loopState head
  let tagged := tagState opened
  let first := decide (i = 0)
  let out := headerState tagged first
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have keepImage {t : Cpu} {seen} (ran : LinkedExecution base au pre seen t) :
      expand.Loaded (routineAddress base expand) t.mem.read :=
    ran.keeps_routine expand loadedAt (fun j hj => (c.text j hj).2.2)
  have openedPC : opened.rip = routineAddress base expand + 0xb5#64 := by
    simpa only [if_pos more] using inv.guard_path room more.le
  have guard := loop_fetched head inv.pc inv.live inv.df (keepImage prior) c.text
    (by rw [inv.sp]; exact c.progress_read)
  have through := prior.append guard
  have tagAddr : tagPointer opened = b.scratch.base + BitVec.ofNat 64 (128 + info.bytes.size) := by
    change head.regs.get .r12 + 128#64 + head.regs.get .rbx = _
    rw [inv.scratch, inv.infoLength, BitVec.ofNat_add, BitVec.add_assoc]
  have tagWrite : canonical (tagPointer opened) = true ∧ au.writable (tagPointer opened) := by
    rw [tagAddr]
    have on := caller_region_contains_offset _ c.valid.scratch (128 + info.bytes.size) (by first | decide | omega)
    exact ⟨c.canonicalBuffers _ (.inr (.inl on)), c.writableScratch _ on⟩
  have openedDF : opened.flags.df = false := by
    simpa only [opened, loopState, Flags.sub, Flags.fromResult] using inv.df
  have taggedRun := tag_fetched opened openedPC inv.live openedDF (keepImage through) c.text tagWrite
  have tagCounter : opened.regs.get .r15 = 1#64 ↔ i = 0 := by
    change head.regs.get .r15 = 1#64 ↔ _
    rw [inv.counter]
    have bound := hkdfCounter_bound length i room.lengthBound ((hkdfMoreBlocks length i).mpr more)
    constructor
    · intro same
      have n := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by first | decide | omega)] at n
      change i + 1 = 1 at n
      omega
    · rintro rfl
      rfl
  have tagPC : tagged.rip = routineAddress base expand + (if first then 0xc7#64 else 0xe0#64) := by
    change opened.rip + (if opened.regs.get .r15 = 1#64 then 18#64 else 43#64) = _
    rw [openedPC, BitVec.add_assoc]
    by_cases initial : i = 0
    · rw [if_pos (tagCounter.mpr initial)]
      simp only [first, initial, decide_true, if_true] <;> rfl
    · rw [if_neg (fun h => initial (tagCounter.mp h))]
      simp only [first, decide_eq_false_iff_not.mpr initial, Bool.false_eq_true, if_false] <;> rfl
  have taggedDF : tagged.flags.df = false := by
    simpa only [tagged, tagState, Flags.sub, Flags.fromResult] using openedDF
  have scratch : tagged.regs.get .r12 = b.scratch.base := by
    simpa (config := {decide := true}) only [tagged, tagState, opened, loopState, Regs.get_set_ne] using inv.scratch
  have count : tagged.regs.get .rbx = BitVec.ofNat 64 info.bytes.size := by
    simpa (config := {decide := true}) only [tagged, tagState, opened, loopState, Regs.get_set_ne] using inv.infoLength
  have header := header_fetched tagged first tagPC inv.live taggedDF (keepImage (through.append taggedRun)) c.text
    (by rw [scratch]; exact c.scratch_word 16 (by first | decide | omega))
    (by rw [scratch]; exact c.scratch_word 24 (by first | decide | omega))
  have pc : out.rip = routineAddress base expand + (if i = 0 then 0xd9#64 else 0xf2#64) := by
    change tagged.rip + 18#64 = _
    rw [tagPC, BitVec.add_assoc]
    by_cases initial : i = 0
    · simp only [first, initial, decide_true, if_true] <;> rfl
    · simp only [first, if_neg initial, decide_eq_false_iff_not.mpr initial, Bool.false_eq_true, if_false] <;> rfl
  have tagMem : byteView tagged.mem = headerTag b info i (byteView head.mem) := by
    have v : (opened.regs.get .r15).setWidth 8 = (UInt8.ofNat (i + 1)).toBitVec := by
      change (head.regs.get .r15).setWidth 8 = _
      rw [inv.counter]
      exact (BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64) (i + 1)).trans (UInt8.toBitVec_ofNat' _).symm
    change byteView (opened.mem.write (tagPointer opened) ((opened.regs.get .r15).setWidth 8)) = _
    rw [byteView_write, tagAddr, v]
    rfl
  have written : byteView out.mem = writtenHeaders b info i (byteView head.mem) :=
    header_contents tagged head b info i scratch count tagMem
  have cells : HeaderCells b info i (byteView head.mem) (byteView out.mem) := by
    rw [written]
    exact written_headers_cells b info i (byteView head.mem) c.valid.scratch cap
  have keep (r : GPR) (notA : r ≠ .rax) : out.regs.get r = head.regs.get r := by
    simp only [out, headerState, tagged, tagState, opened, loopState, Regs.get_set_ne _ _ _ _ notA.symm]
  let obs := (rangeEvents loopCode head ++ rangeEvents tagCode opened) ++ rangeEvents (headerCode first) tagged
  have executes : LinkedExecution base au head obs out := (guard.append taggedRun).append header
  have outLive : out.ms = none := inv.live
  have outDF : out.flags.df = false := taggedDF
  exact ⟨out, obs, executes, ⟨pc, outLive, outDF, keep, cells, rfl, rfl⟩⟩

theorem ExpandCall.prepare_header {base au s b prk info length i head events}
    (c : ExpandCall base au s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base au s events head) (inv : LoopInvariant base b s head prk info length i)
    (more : i < hkdfBlockCount length) :
    ∃ out obs, LinkedExecution base au head obs out ∧ HeaderResult base b head out info i obs :=
  c.toExpandLocalCall.prepare_header room c.loaded prior inv more

end Crypto.HKDFSHA256.X86_64
