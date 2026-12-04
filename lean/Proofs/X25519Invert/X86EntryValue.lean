import Proofs.X25519Invert.X86Entry

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView nthWord)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside)
open Crypto.Poly1305.X86_64 (entered_caller_state)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

def inputWords (s : Cpu) : Words := memoryWords s (s.regs.get .rsi)
def outputWords (s t : Cpu) : Words := memoryWords t (s.regs.get .rdi)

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
  have src : (entryState s).regs.get .rsi = s.regs.get .rsi := by
    rw [show (entryState s).regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)]
  rw [src, words_as_read, words_as_read]
  apply ARM64.readWords_of_cells
  intro j hj
  let p := s.regs.get .rsi + BitVec.ofNat 64 j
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
  obtain ⟨mem, sp, _, _, _, _⟩ := initialize_effect (entryState s) status (entry_separation r)
  have headSP : (entryHead s).regs.get .rsp = (entryState s).regs.get .rsp := sp
  have headMem : (entryHead s).mem = initWrites (entryState s) := mem
  have one : EthLib.Base.ByteOrder.ofLE ((⟨1, 0, 0, 0⟩ : Words).bytes) = 1 := by decide +kernel
  refine ⟨?_, ?_⟩
  · unfold savedInput
    rw [words_as_read, headSP, headMem, initWrites, writes_byteView, ← saved_input r]
    calc
      _ = readWords (byteView (writes (entryState s).mem ((entryState s).regs.get .rsp)
            (nthWord (inputWords (entryState s))) 4)) ((entryState s).regs.get .rsp) := by
        apply ARM64.readWords_of_cells
        intro j hj
        apply writeWords_outside
        rw [ARM64.translated_difference, BitVec.toNat_sub, BitVec.toNat_ofNat j 64, Nat.mod_eq_of_lt (by omega : j < 2^64)]
        change 32 ≤ (2^64 - 32 + j) % 2^64
        rw [Nat.mod_eq_of_lt (by omega : 2^64 - 32 + j < 2^64)]
        omega
      _ = _ := read_written _ _ _
  · unfold accumulator
    rw [words_as_read, headSP, headMem, initWrites, read_written]
    exact one

end Crypto.X25519.Invert.X86_64
