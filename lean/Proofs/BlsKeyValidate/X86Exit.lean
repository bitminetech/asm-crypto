import Proofs.BlsKeyValidate.X86FinishTrace
import Proofs.BlsKeyValidate.X86Admission
import Reference.BlsKeyValidate

set_option maxRecDepth 24000
set_option maxHeartbeats 700000

namespace Crypto.BlsKeyValidate.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.X86_64 (Event DataByte MemoryEffect platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.HMACSHA256.X86_64 (returnCode restored_stack_and_link restored_live restored_status restored_register
  pushedMemory frame_saved_memory frame_saved_word savedBase savedOffset)
open Crypto.BlsG1Uncompress.X86_64 (CallerABI callerInput callerLink callerEncoded)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)

def slots (s : Cpu) : Region := slice (workStack s) 2664 48

theorem slots_base (s : Cpu) : (slots s).base = savedBase s := by
  unfold slots workStack slice savedBase
  dsimp only
  bv_omega

theorem slots_valid {adx base s actual} (r : Resources adx base s actual) : (slots s).Valid :=
  slice_valid _ _ _ (work_valid r.room) (by decide : 2664 + 48 ≤ 2712) (by decide)

theorem slots_inside {adx base s actual} (r : Resources adx base s actual) (p : Val)
    (h : (slots s).Contains p) : (workStack s).Contains p :=
  slice_inside _ _ _ (work_valid r.room) (by decide : 2664 + 48 ≤ 2712) (by decide) p h

theorem stored_frame (m : Mem) (area : Region) (valid : area.Valid) (size : area.bytes = 8)
    (word p : Val) (away : ¬area.Contains p) :
    (m.writeSize .q area.base word).read p = m.read p := by
  apply MemoryEffect.frame (.write .q area.base word)
  rintro ⟨j, hj, rfl⟩
  exact away (caller_region_contains_offset area valid j (by rw [size]; exact hj))

theorem close_held {adx base s t u actual es} (r : Resources adx base s actual)
    (entry : Entered base s t)
    (child : LinkedReplay (BlsKeyValidatePoint.X86_64.family adx (pointBase base))
      (childAuthority adx base s t actual) t es u) :
    ∀ p, (slots s).Contains p → u.mem.read p = (pushedMemory s 6).read p := by
  intro p held
  obtain ⟨_, work, link, point⟩ := child_regions entry
  have valid := work_valid r.room
  have apart off len (h : off + len ≤ 2664) (pos : 0 < len)
      (found : (slice (workStack s) off len).Contains p) : False :=
    slices_disjoint (workStack s) off len 2664 48 valid h (by decide : 2664 + 48 ≤ 2712) pos (by decide) p ⟨found, held⟩
  have stable := child.keeps_unwritable p (fun w => by
    have exclusive : (BlsKeyValidatePoint.X86_64.workStack t).Contains p ∨
        (BlsG1Uncompress.X86_64.callerOutput t).Contains p := w.2
    rcases exclusive with workHit | pointHit
    · exact apart 0 2504 (by decide) (by decide) (work ▸ workHit)
    · exact apart 2512 144 (by decide) (by decide) (point ▸ pointHit))
  rw [stable, entry.memory, ← entry.stack]
  change ((pushedMemory s 6).writeSize .q (callerLink t).base (pointLink base)).read p = _
  have noLink : ¬(callerLink t).Contains p := fun h => apart 2504 8 (by decide) (by decide) (link ▸ h)
  exact stored_frame _ (callerLink t)
    (link.symm ▸ slice_valid (workStack s) 2504 8 valid (by decide : 2504 + 8 ≤ 2712) (by decide))
    rfl _ _ noLink

def Flag (s t : Cpu) : BitVec 64 := t.mem.readSize .q (output s).base

structure Result (s t : Cpu) : Prop where
  abi : CallerABI s t
  platform : platformState t = platformState s
  status : t.regs.get .rax = 0#64
  flag : Flag s t = reference (callerEncoded s)

theorem close {adx base s u actual es} (r : Resources adx base s actual)
    (path : LinkedReplay (family adx base) (authority adx base s actual) s es u)
    (pc : u.rip = pointLink base) (stack : u.regs.get .rsp = s.regs.get .rsp - 200#64)
    (dst : u.regs.get .rbp = s.regs.get .rsi) (live : u.ms = none)
    (status : u.regs.get .rax = BlsKeyValidatePoint.status (callerEncoded s))
    (saved : ∀ p, (slots s).Contains p → u.mem.read p = (pushedMemory s 6).read p) :
    let out := execute finish u
    LinkedReplay (family adx base) (authority adx base s actual) u (observations finish u) out ∧
      Result s out := by
  let v := publishState u
  let out := execute finish u
  change LinkedReplay _ _ u (observations finish u) out ∧ Result s out
  have pub := publish_effect u live
  have stored : v.mem = u.mem.writeSize .q (output s).base (reference (callerEncoded s)) := by
    rw [show v = publishState u from rfl, pub.memory, dst, status, of_point_status]
    rfl
  have oldLink p (hit : (callerLink s).Contains p) : u.mem.read p = s.mem.read p :=
    path.keeps_unwritable p (fun w => r.separated p w.2 (.inr (.inr (.inr hit))))
  have publishLink p (hit : (callerLink s).Contains p) : v.mem.read p = s.mem.read p := by
    rw [stored, stored_frame _ _ r.outputValid rfl _ _ (fun o =>
      r.separated p (.inr o) (.inr (.inr (.inr hit))))]
    exact oldLink p hit
  have linkWord : v.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    have eq := read_word_of_frame r.linkValid (fun p h => byteView_cells (publishLink p h)) 0 (by change 0 + 8 ≤ 8; decide)
    simpa [callerLink, BitVec.add_zero] using eq
  have atLink : v.regs.get .rsp + 152#64 + 48#64 = s.regs.get .rsp := by
    rw [show v = publishState u from rfl, pub.stack, stack]
    bv_omega
  have target : canonical (v.mem.readSize .q (v.regs.get .rsp + 152#64 + 48#64)) = true := by
    rw [atLink, linkWord]
    exact r.returnPC
  have outEq : out = Crypto.HMACSHA256.X86_64.restoredState v 152#64 7 := by
    change execute (publish ++ returnCode 152#64 7) u = _
    rw [execute, List.foldl_append]
    exact Poly1305.X86_64.caller_leave_execution v _ _ pub.live target
  have outLive : out.ms = none := by rw [outEq, restored_live]; exact pub.live
  have write p (hit : DataByte ⟨true, u.regs.get .rbp, 8⟩ p) : canonical p = true ∧ (authority adx base s actual).writable p := by
    obtain ⟨j, fits, rfl⟩ := hit
    change j < 8 at fits
    have holds := caller_region_contains_offset (output s) r.outputValid j fits
    change _ ∧ (authority adx base s actual).writable (u.regs.get .rbp + _)
    rw [dst]
    exact ⟨r.canonical _ (.inr (.inr holds)), r.write _ (.inr holds), .inr holds⟩
  have read i (bound : i ≤ 6) p (hit : DataByte ⟨false, u.regs.get .rsp + 152#64 + BitVec.ofNat 64 (8 * i), 8⟩ p) :
      canonical p = true ∧ (authority adx base s actual).readable p := by
    obtain ⟨j, fits, rfl⟩ := hit
    change j < 8 at fits
    have addr : u.regs.get .rsp + 152#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j =
        (slots s).base + BitVec.ofNat 64 (8 * i + j) := by
      rw [stack, slots_base, BitVec.ofNat_add]
      unfold savedBase
      bv_omega
    change canonical (_ + BitVec.ofNat 64 j) = true ∧ _
    rw [addr]
    have owns : (scopeAt adx base s).protected ((slots s).base + BitVec.ofNat 64 (8 * i + j)) := by
      by_cases last : i = 6
      · subst i
        have atRead : (slots s).base + BitVec.ofNat 64 (8 * 6 + j) =
            (callerLink s).base + BitVec.ofNat 64 j := by
          rw [slots_base, BitVec.ofNat_add]
          unfold savedBase callerLink
          bv_omega
        rw [atRead]
        exact .inl (.inr (.inr (.inr (caller_region_contains_offset _ r.linkValid j fits))))
      · exact .inr (.inl (slots_inside r _ (caller_region_contains_offset (slots s) (slots_valid r)
          (8 * i + j) (by change _ < 48; omega))))
    exact ⟨r.canonical _ owns, r.read _ owns, owns⟩
  have run := retire_fragment (suffix_checked adx) (show u.rip = base + BitVec.ofNat 64 29 from pc)
    (path.keeps_code ⟨r.wrapper.code.code, r.wrapper.code.separate⟩ r.ownCode)
    r.wrapper.code (suffix_data u live _ write read) outLive
  obtain ⟨sp, ret, mem⟩ := restored_stack_and_link v 152#64 7
  refine ⟨run, ⟨⟨?_, ?_, ?_, outLive⟩, (path.append run).keeps_platform, ?_, ?_⟩⟩
  · rw [outEq, sp, ← show 48#64 + 8#64 = 56#64 from rfl, ← BitVec.add_assoc, atLink]
  · rw [outEq, ret, atLink, linkWord]
  · intro i
    rw [outEq, restored_register, show v = publishState u from rfl, pub.stack, stack,
      show s.regs.get .rsp - 200#64 + 152#64 = savedBase s by unfold savedBase; bv_omega]
    have kept p (hit : (slots s).Contains p) : v.mem.read p = (pushedMemory s 6).read p := by
      rw [stored, stored_frame _ _ r.outputValid rfl _ _ (fun o =>
        r.outputSeparate p ⟨slots_inside r p hit, o⟩)]
      exact saved p hit
    have low : savedOffset i + 8 ≤ (slots s).bytes := by
      change 8 * (5 - i.val) + 8 ≤ 48
      omega
    have same := read_word_of_frame (slots_valid r) (fun p h => byteView_cells (kept p h)) _ low
    rw [slots_base] at same
    have word := frame_saved_word .key s i
    rw [frame_saved_memory] at word
    exact same.trans word
  · rw [outEq, restored_status]
    exact pub.status
  · unfold Flag
    rw [outEq, mem, stored, Crypto.X86_64.read64_write64]

end Crypto.BlsKeyValidate.X86_64
