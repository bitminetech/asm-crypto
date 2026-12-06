import Proofs.AES128GCMAE.X86HashEntry
import Proofs.AES128GCMAE.X86InitializedBlocks

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event MemoryEffect)
open Crypto.X86_64.Linked (LinkedReplay)
open AES128GHASH (ethUpdate)
open AES128GHASH.X86_64 (limbsAt limbsAt_bytes inputRegion yRegion frameRegion message runCall callCode count)
open Crypto.Reference (gcmBlockValue)

theorem limbs_block_value (m : Mem) (p : Val) : (limbsAt m p).pack = gcmBlockValue (blockAt m p) := by
  rw [limbsAt_bytes]
  simp only [gcmBlockValue, blockAt, Vector.toList_ofFn, AES128GHASH.X86_64.blockOfBytes, AES128GHASH.X86_64.bytesAt]

theorem hash_state_region {base : Val} (call : Invocation base) {s : Cpu} (window : HashWindow call s) :
    yRegion s = regionSlice (callStack call.cpu) 1432 16 := by
  rw [yRegion, window.accum, workspace_address, BitVec.add_assoc]
  rfl

theorem hash_frame_region {base : Val} (call : Invocation base) {s : Cpu} (window : HashWindow call s) :
    frameRegion s = regionSlice (callStack call.cpu) 584 72 := by
  rw [frameRegion, Crypto.HMACSHA256.stackRegion, window.stack, workspace_address]
  simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem hash_link_frame {base : Val} (call : Invocation base) (m : Mem) (address : Val) (p : Val)
    (off : ¬(regionSlice (callStack call.cpu) 656 8).Contains p) :
    (m.writeSize .q (wrapperStack call.cpu - 8#64) address).read p = m.read p := by
  apply MemoryEffect.frame (MemoryEffect.write .q _ address)
  rintro ⟨i, width, pos⟩
  apply off
  have saved : wrapperStack call.cpu - 8#64 = (callStack call.cpu).base + 656#64 := by
    rw [workspace_address, show 664#64 = 656#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  rw [pos, saved]
  exact caller_region_contains_offset _ (stack_slot call 656 8 (by decide)).1 i width

structure HashPhaseTrace {base : Val} (call : Invocation base) (site : HashSite) (s out : Cpu) (events : List Event) : Prop where
  replay : ∃ (prior : List Event) (start : LinkedReplay (family base) call.authority call.cpu prior (step site.call.instruction s))
      (window : HashWindow call (step site.call.instruction s)) (child : List Event),
    out = runCall (step site.call.instruction s) ∧
    inputRegion (step site.call.instruction s) = inputRegion s ∧
    s.regs.get .rsp = wrapperStack call.cpu ∧ s.rip = wrapperPC base site.call.offset ∧
    AES128GHASH.X86_64.Replay (hashBase base) (hashInvocation call start window).authority (step site.call.instruction s)
      (callCode (count (step site.call.instruction s)).toNat) child out ∧
    events = site.call.event s :: child

structure HashPhaseResult {base : Val} (site : HashSite) (call : Invocation base) (input out : Cpu) : Prop where
  returns : out.rip = wrapperPC base site.returnOffset
  stack : out.regs.get .rsp = wrapperStack call.cpu
  live : out.ms = none
  work : WorkRegisters call.cpu out
  accum : gcmBlockValue (blockAt out.mem (wrapperStack call.cpu + 768#64)) =
    ethUpdate (gcmBlockValue (blockAt input.mem (wrapperStack call.cpu + 768#64)))
      (gcmBlockValue (blockAt input.mem (wrapperStack call.cpu + 704#64)))
      (message input.mem (inputRegion input).base (inputRegion input).bytes)
  frame : ∀ p, ¬(regionSlice (callStack call.cpu) 1432 16).Contains p →
    ¬(regionSlice (callStack call.cpu) 584 80).Contains p → out.mem.read p = input.mem.read p

attribute [local irreducible] runCall Mem.writeSize message

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3500000 in
theorem hash_phase {base : Val} (site : HashSite) (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (pc : s.rip = wrapperPC base site.call.offset) (args : HashArguments call s)
    (linkInput : (regionSlice (callStack call.cpu) 656 8).Disjoint (inputRegion s)) :
    ∃ out events, LinkedReplay (family base) call.authority s events out ∧
      events.length = 1 + (callCode (count s).toNat).length ∧
      HashPhaseResult site call s out ∧ HashPhaseTrace call site s out events := by
  let child := step site.call.instruction s
  obtain ⟨entry, window, resume, work, input, memory⟩ := hash_call_entry site call start pc args
  obtain ⟨events, ran, native, cost, correct⟩ := run_hash call (start.append entry) window work
  have keepMessage : message child.mem (inputRegion child).base (inputRegion child).bytes =
      message s.mem (inputRegion s).base (inputRegion s).bytes := by
    rw [input, memory]
    apply ByteArray.ext
    apply Array.ext
    · simp only [ByteArray.size_data, AES128GHASH.X86_64.message_size]
    · intro i inside insideRight
      change (message (s.mem.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base site.returnOffset))
        (inputRegion s).base (inputRegion s).bytes)[i]'inside =
        (message s.mem (inputRegion s).base (inputRegion s).bytes)[i]'insideRight
      simp only [AES128GHASH.X86_64.message_byte, AES128GHASH.X86_64.bytesAt]
      congr 1
      apply hash_link_frame call
      have address := caller_region_contains_offset _ args.sharedInput.valid i (by simpa only [ByteArray.size_data, AES128GHASH.X86_64.message_size] using inside)
      exact fun hit => linkInput _ ⟨hit, address⟩
  have accum := correct.accum
  rw [limbs_block_value, limbs_block_value, limbs_block_value, keepMessage, memory,
    block_link_keep call _ 768 (by decide), block_link_keep call _ 704 (by decide)] at accum
  refine ⟨_, _, entry.append ran, ?_, ⟨hash_return site call correct resume, correct.rsp, correct.live,
    correct.work, accum, ?_⟩, ⟨_, start.append entry, window, events, rfl, input, args.stack, pc, native, rfl⟩⟩
  · rw [List.length_append, List.length_singleton, cost]
    change (1 + (callCode (inputRegion child).bytes).length) = _
    rw [input]
    rfl
  · intro p outsideY outsideFrame
    have part (off len : Nat) (low : 584 ≤ off) (hi : off + len ≤ 664)
        (inside : (regionSlice (callStack call.cpu) off len).Contains p) : False :=
      outsideFrame (Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ call.stackAccess.valid low hi
        (by change 584 + 80 ≤ 1536; decide) _ inside)
    have saved := hash_link_frame call s.mem (wrapperPC base site.returnOffset) p (part 656 8 (by decide) (by decide))
    have stable := correct.frame p (by rwa [hash_state_region call window])
      (fun hit => part 584 72 (by decide) (by decide) (hash_frame_region call window ▸ hit))
    exact stable.trans (by rw [memory]; exact saved)

end Crypto.AES128GCMAE.X86_64
