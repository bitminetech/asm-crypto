import Proofs.BlsFp2SignBit.X86StandardBranches
import Proofs.BlsFpCanonical.X86Grants

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots saveCode frame_prologue_events frameEnterEvents rangeEvents rangeEvents_append
  staticEvents enteredFrame entered_frame_live entered_frame_pc localAccesses)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsFpCanonical.X86_64 (push_offset window)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)

private theorem no_move_access (s : Cpu) (dst src : GPR) : localAccesses s (move dst src) = some [] := rfl

private theorem lea_access (s : Cpu) (dst src : GPR) (offset : Val) (n : Nat) :
    localAccesses s ⟨.lea .q dst (fromReg src offset), n⟩ = some [] := rfl

private theorem word_access (s : Cpu) (dst base : GPR) (off : Val) (n : Nat) :
    localAccesses s (loadWord dst base off n) = some [⟨false, s.regs.get base + off, 8⟩] := by
  simp [loadWord, localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    fromReg, Ea.addr, Ea.offset, Size.bytes]

private theorem first_args_events (s : Cpu) (live : s.ms = none) :
    rangeEvents prepareFirst s = staticEvents s.rip prepareFirst [[], [], [], []] := by
  simp (config := {decide := true}) [prepareFirst, rangeEvents, staticEvents, Crypto.HMACSHA256.X86_64.rangeAddresses,
    no_move_access, lea_access, move_effect, lea_from, live, BitVec.add_assoc]

theorem first_observations (s : Cpu) (live : s.ms = none) :
    rangeEvents beforeFirst s = frameEnterEvents .key s.rip (stack s) ++
      staticEvents (s.rip + 14#64) prepareFirst [[], [], [], []] := by
  have split : beforeFirst = saveCode .key ++ prepareFirst := rfl
  have current := (entered_frame_live .key s).trans live
  have ip : (enteredFrame .key s).rip = s.rip + 14#64 := entered_frame_pc .key s
  rw [split, rangeEvents_append, frame_prologue_events _ _ live]
  change frameEnterEvents .key s.rip (stack s) ++ rangeEvents prepareFirst (execute (saveCode .key) s) = _
  rw [prologue_effect _ live, first_args_events _ current, ip]

theorem second_observations (s : Cpu) (live : s.ms = none) :
    rangeEvents beforeSecond s = staticEvents s.rip beforeSecond [[⟨false, stack s, 8⟩], [], []] := by
  simp (config := {decide := true}) [beforeSecond, stack, rangeEvents, staticEvents,
    Crypto.HMACSHA256.X86_64.rangeAddresses, word_access, lea_access, load_word_effect, lea_from,
    live, BitVec.add_assoc]

theorem Invocation.entry_stack_write {base : Val} (c : Invocation base) (off width : Nat) (fits : off + width ≤ 344) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨true, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ := by
  have valid : (ownedStack c.cpu).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid
    (by change 0 + 344 ≤ 352; decide)
  have write := window true valid c.writeStack off width fits
  simpa [ownedStack, Crypto.HMACSHA256.regionSlice] using write

private theorem shifted (sp : Val) (off : Nat) (inside : off ≤ 344) :
    sp - BitVec.ofNat 64 off = sp - 344#64 + BitVec.ofNat 64 (344 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 344 off (by omega) inside]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, ← BitVec.add_assoc (-344#64), show -344#64 + 344#64 = 0#64 by decide +kernel,
    BitVec.zero_add]

theorem Invocation.first_grants {base : Val} (c : Invocation base) {e : Event}
    (seen : e ∈ observations beforeFirst c.cpu) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (byte : DataByte a p) : canonical p = true ∧
      if a.write then c.authority.writable p else c.authority.readable p := by
  change e ∈ rangeEvents beforeFirst c.cpu at seen
  rw [first_observations c.cpu c.live, frameEnterEvents, List.append_assoc] at seen
  rcases List.mem_append.mp seen with push | other
  · obtain ⟨i, fits, atStack⟩ := push_offset saveSlots _ _ push member
    change i < 6 at fits
    have offset := shifted (stack c.cpu) (8 * (i + 1)) (by omega)
    rw [atStack, offset] at byte ⊢
    exact c.entry_stack_write _ 8 (by omega) p byte
  · simp only [staticEvents, prepareFirst, Crypto.HMACSHA256.X86_64.rangeAddresses, List.zip_cons_cons,
      List.zip_nil_left, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at other
    rcases other with rfl | rfl | rfl | rfl | rfl <;> cases member

end Crypto.BlsFp2SignBit.X86_64.StandardCall
