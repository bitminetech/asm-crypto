import Proofs.BlsFpCanonical.X86ADXEqual
import Proofs.BlsFp2Sgn0.X86ADXBranches
import Proofs.BlsFpCanonical.X86Trace
import Proofs.BlsFpCanonical.X86Grants

namespace Crypto.BlsFp2Sgn0.X86_64.ADX

open X86 Crypto.Baseline

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots saveCode frame_prologue_events frameEnterEvents rangeEvents rangeEvents_append
  staticEvents enteredFrame entered_frame_live entered_frame_pc localAccesses saveEvents saveRegister run_save_registers)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsFpCanonical.X86_64 (push_offset window framed framed_effect framed_pc stackAllocate)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (lea_from)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)

private theorem no_move_access (s : Cpu) (dst src : GPR) : localAccesses s (move dst src) = some [] := rfl

private theorem lea_access (s : Cpu) (dst src : GPR) (offset : Val) (n : Nat) :
    localAccesses s ⟨.lea .q dst (fromReg src offset), n⟩ = some [] := rfl

private theorem first_args_events (s : Cpu) (live : s.ms = none) :
    rangeEvents prepareFirst s = staticEvents s.rip prepareFirst [[], [], [], []] := by
  simp (config := {decide := true}) [prepareFirst, rangeEvents, staticEvents, Crypto.HMACSHA256.X86_64.rangeAddresses,
    no_move_access, lea_access, move_effect, lea_from, live, BitVec.add_assoc]

private theorem push_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    rangeEvents (slots.map Crypto.Kzg.FrMul.X86_64.pushInstruction) s =
      saveEvents s.rip (stack s) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨r,n⟩ := slot
    rw [List.map_cons, rangeEvents, Crypto.Kzg.FrMul.X86_64.call_push_step _ _ live]
    have live' : (saveRegister s (r,n)).ms = none := live
    rw [ih _ live']
    change _ :: saveEvents (saveRegister s (r,n)).rip ((saveRegister s (r,n)).regs.get .rsp) tail = _
    have stackNext : (saveRegister s (r,n)).regs.get .rsp = stack s - 8#64 := Regs.get_set_same s.regs .rsp _
    have pcNext : (saveRegister s (r,n)).rip = s.rip + BitVec.ofNat 64 n := rfl
    rw [stackNext, pcNext]
    rfl

theorem first_observations (s : Cpu) (live : s.ms = none) :
    rangeEvents beforeFirst s = saveEvents s.rip (stack s) saveSlots ++
      [(s.rip + 10#64, stackAllocate, [])] ++ staticEvents (s.rip + 14#64) prepareFirst [[], [], [], []] := by
  have split : beforeFirst = Crypto.BlsFpCanonical.X86_64.prologue ++ prepareFirst := rfl
  have prologue : Crypto.BlsFpCanonical.X86_64.prologue =
      saveSlots.map Crypto.Kzg.FrMul.X86_64.pushInstruction ++ [stackAllocate] := rfl
  have pushes := run_save_registers saveSlots s live
  change execute (saveSlots.map Crypto.Kzg.FrMul.X86_64.pushInstruction) s = _ at pushes
  have prefixPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  rw [split, rangeEvents_append]
  change rangeEvents Crypto.BlsFpCanonical.X86_64.prologue s ++
    rangeEvents prepareFirst (execute Crypto.BlsFpCanonical.X86_64.prologue s) = _
  rw [framed_effect s live, prologue, rangeEvents_append]
  change (rangeEvents (saveSlots.map Crypto.Kzg.FrMul.X86_64.pushInstruction) s ++
    rangeEvents [stackAllocate] (execute (saveSlots.map Crypto.Kzg.FrMul.X86_64.pushInstruction) s)) ++ _ = _
  rw [push_events _ _ live, pushes, first_args_events _ (by exact live), framed_pc]
  change saveEvents s.rip (stack s) saveSlots ++ [((saveSlots.foldl saveRegister s).rip, stackAllocate, [])] ++ _ = _
  rw [prefixPC]

theorem Invocation.entry_stack_write {base : Val} (c : Invocation base) (off width : Nat) (fits : off + width ≤ 280) :
    Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨true, (wideStack c.cpu).base + BitVec.ofNat 64 off, width⟩ := by
  have valid : (ownedStack c.cpu).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid
    (by change 0 + 280 ≤ 288; decide)
  have write := window true valid c.writeStack off width fits
  simpa [ownedStack, Crypto.HMACSHA256.regionSlice] using write

private theorem shifted (sp : Val) (off : Nat) (inside : off ≤ 280) :
    sp - BitVec.ofNat 64 off = sp - 280#64 + BitVec.ofNat 64 (280 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 280 off (by omega) inside]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, ← BitVec.add_assoc (-280#64), show -280#64 + 280#64 = 0#64 by decide +kernel,
    BitVec.zero_add]

theorem Invocation.first_grants {base : Val} (c : Invocation base) {e : Event}
    (seen : e ∈ observations beforeFirst c.cpu) {a : DataAccess} (member : a ∈ e.2.2)
    (p : Val) (byte : DataByte a p) : canonical p = true ∧
      if a.write then c.authority.writable p else c.authority.readable p := by
  change e ∈ rangeEvents beforeFirst c.cpu at seen
  rw [first_observations c.cpu c.live, List.append_assoc] at seen
  rcases List.mem_append.mp seen with push | other
  · obtain ⟨i, fits, atStack⟩ := push_offset saveSlots _ _ push member
    change i < 6 at fits
    have offset := shifted (stack c.cpu) (8 * (i + 1)) (by omega)
    rw [atStack, offset] at byte ⊢
    exact c.entry_stack_write _ 8 (by omega) p byte
  · simp only [staticEvents, prepareFirst, Crypto.HMACSHA256.X86_64.rangeAddresses, List.zip_cons_cons,
      List.zip_nil_left, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at other
    rcases other with rfl | rfl | rfl | rfl | rfl <;> cases member

end Crypto.BlsFp2Sgn0.X86_64.ADX
