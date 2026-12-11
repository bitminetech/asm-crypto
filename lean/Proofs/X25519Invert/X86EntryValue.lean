import Proofs.X25519Invert.X86Entry

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Mul.Standard.X86_64 (writes writes_byteView nthWord)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside)
open Crypto.Poly1305.X86_64 (entered_caller_state)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

def inputWords (s : Cpu) : Words := memoryWords s (s.regs.get .rdi)
def outputWords (s t : Cpu) : Words := memoryWords t (s.regs.get .rsi)

theorem words_as_read (s : Cpu) (p : Val) : memoryWords s p = readWords (byteView s.mem) p := by
  simp [memoryWords, readWords, byteView_read64]

theorem read_written (m : Mem) (p : Val) (w : Words) :
    readWords (byteView (writes m p (nthWord w) 4)) p = w := by
  rw [writes_byteView]
  have shape : writeWords (byteView m) p (nthWord w) 4 = storeWords (byteView m) p w := by
    simp [writeWords, storeWords, nthWord]
  rw [shape]
  exact ARM64.read_store _ _ _

theorem saved_area (s : Cpu) : savedBase s = (regionSlice (fullStack s) 152 48).base := by
  change s.regs.get .rsp - 48#64 = s.regs.get .rsp - 200#64 + 152#64
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem saved_input {a : Authority} {s : Cpu} (r : EntryRegions a s) :
    inputWords (entryState s) = inputWords s := by
  obtain ⟨_, _, regs, mem⟩ := entered_caller_state s 72#64 4
  unfold inputWords
  have src : (entryState s).regs.get .rdi = s.regs.get .rdi := by
    rw [show (entryState s).regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
  rw [src, words_as_read, words_as_read]
  apply ARM64.readWords_of_cells
  intro j hj
  let p := s.regs.get .rdi + BitVec.ofNat 64 j
  have outside : ¬(fullStack s).Contains p := by
    intro inside
    exact r.inputApart p ⟨inside, caller_region_contains_offset _ r.inputValid j hj⟩
  have pushedApart : 48 ≤ (p - savedBase s).toNat := by
    rw [saved_area]
    exact r.stack_outside 152 48 (by decide) p outside
  have edge := frame_saved_outside .entry s p pushedApart
  have stackMem : (entryState s).mem = (Crypto.HMACSHA256.X86_64.enteredFrame .entry s).mem :=
    mem.trans (Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s).symm
  change (byteView (entryState s).mem).cells p = _
  simp only [stackMem, byteView, Arm64.Memory.ofFn, edge]
  rfl

theorem entry_value {a : Authority} {s : Cpu} (r : EntryRegions a s) (live : s.ms = none) :
    savedInput (entryHead s) = inputWords s ∧ EthLib.Base.ByteOrder.ofLE (accumulator (entryHead s)).bytes = 1 := by
  have status : (entryState s).ms = none := (entered_caller_state s 72#64 4).1.trans live
  obtain ⟨mem, sp, _, ptr, _, _, _⟩ := initialize_effect (entryState s) status
  have headSP : (entryHead s).regs.get .rsp = (entryState s).regs.get .rsp := sp
  have headMem : (entryHead s).mem = initWrites (entryState s) := mem
  have one : EthLib.Base.ByteOrder.ofLE ((⟨1, 0, 0, 0⟩ : Words).bytes) = 1 := by decide +kernel
  refine ⟨?_, ?_⟩
  · unfold savedInput
    change memoryWords (entryHead s) ((entryHead s).regs.get .r13) = _
    have src : (entryHead s).regs.get .r13 = (entryState s).regs.get .rdi := ptr
    rw [src, words_as_read, headMem, initWrites, writes_byteView, ← saved_input r]
    unfold inputWords
    rw [words_as_read]
    apply ARM64.readWords_of_cells
    intro n hn
    apply writeWords_outside
    have regs := (entered_caller_state s 72#64 4).2.2.1
    change (entryState s).regs = _ at regs
    rw [regs, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi),
      stack_coordinates, BitVec.add_assoc]
    exact r.stack_outside 112 32 (by decide) _
      (fun p => r.inputApart _ ⟨p, caller_region_contains_offset _ r.inputValid _ hn⟩)
  · unfold accumulator
    rw [words_as_read, headSP, headMem, initWrites, read_written]
    exact one

set_option maxHeartbeats 800000 in
theorem entry_input_apart {a : Authority} {s : Cpu} (r : EntryRegions a s) (live : s.ms = none) :
    InputApart (entryHead s) := by
  obtain ⟨status, _, regs, _⟩ := entered_caller_state s 72#64 4
  obtain ⟨_, sp, _, source, _, _, _⟩ := initialize_effect (entryState s) (status.trans live)
  have g : (entryState s).regs = _ := regs
  have stack : (entryHead s).regs.get .rsp = (fullStack s).base + 80#64 := by
    rw [show (entryHead s).regs.get .rsp = _ from sp, g, Regs.get_set_same, stack_coordinates]
  have ptr : (entryHead s).regs.get .r13 = s.regs.get .rdi := by
    rw [show (entryHead s).regs.get .r13 = _ from source, g,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
  intro n hn
  have outside : ¬(fullStack s).Contains (s.regs.get .rdi + BitVec.ofNat 64 n) :=
    fun p => r.inputApart _ ⟨p, caller_region_contains_offset _ r.inputValid _ hn⟩
  have link : (fullStack s).base + 80#64 - 8#64 = (fullStack s).base + 72#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [OutsideBody, stack, ptr, BitVec.add_sub_cancel, link, BitVec.add_assoc]
  have scratch := r.stack_outside 0 64 (by decide) _ outside
  rw [show (regionSlice (fullStack s) 0 64).base = (fullStack s).base by simp [regionSlice]] at scratch
  exact ⟨scratch, r.stack_outside 72 8 (by decide) _ outside,
    r.stack_outside 80 32 (by decide) _ outside, r.stack_outside 112 32 (by decide) _ outside⟩

end Crypto.X25519.Invert.X86_64
