import Proofs.X25519Invert.X86EntryValue
import Proofs.X25519Invert.X86Exit

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory)
open Crypto.Poly1305.X86_64 (callerStack entered_caller_state)
open Crypto.X25519.Mul.X86_64 (writes_byteView nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)

private theorem saved_distance (sp : Val) (offset n : Nat) (lo : offset ≤ 152) (hi : n < 48) :
    ((sp + BitVec.ofNat 64 (152 + n)) - (sp + BitVec.ofNat 64 offset)).toNat = 152 + n - offset := by
  rw [ARM64.translated_difference]
  have decomposition : 152 + n = 152 + n - offset + offset := by omega
  have layout : BitVec.ofNat 64 (152 + n) = BitVec.ofNat 64 (152 + n - offset) + BitVec.ofNat 64 offset := by
    rw [← BitVec.ofNat_add, ← decomposition]
  rw [layout, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 152 + n - offset < 2^64)]

theorem saved_path_outside (s : Cpu) (p : Val) (n : Nat) (hn : n < 48)
    (located : p = (fullStack s).base + BitVec.ofNat 64 (152 + n)) :
    OutsideLoop (callerStack s 72#64) p := by
  let origin := (fullStack s).base
  have scratchAddress : origin + 80#64 - 80#64 = origin := BitVec.add_sub_cancel _ _
  have linkAddress : origin + 80#64 - 8#64 = origin + BitVec.ofNat 64 72 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have accumAddress : origin + 80#64 + 32#64 = origin + BitVec.ofNat 64 112 := by
    rw [BitVec.add_assoc]
    rfl
  rw [stack_coordinates, located, OutsideLoop, scratchAddress, linkAddress, accumAddress]
  have scratch := saved_distance origin 0 n (by decide) hn
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at scratch
  rw [scratch, saved_distance origin 72 n (by decide) hn, saved_distance origin 112 n (by decide) hn]
  omega

theorem initialization_saves_cell {a : Authority} {s : Cpu} (r : EntryRegions a s) (live : s.ms = none)
    (n : Nat) (hn : n < 48) :
    let p := (fullStack s).base + BitVec.ofNat 64 (152 + n)
    (byteView (entryHead s).mem).cells p = (byteView (entryState s).mem).cells p := by
  obtain ⟨status, _, regs, _⟩ := entered_caller_state s 72#64 4
  have stack : (entryState s).regs.get .rsp = (fullStack s).base + 80#64 := by
    rw [show (entryState s).regs = _ from regs, Regs.get_set_same, stack_coordinates]
  have mem : (entryHead s).mem = initWrites (entryState s) :=
    (initialize_effect (entryState s) (status.trans live) (entry_separation r)).1
  change (byteView (entryHead s).mem).cells _ = _
  rw [mem, initWrites, writes_byteView, writes_byteView, stack, BitVec.add_assoc]
  have accum := saved_distance (fullStack s).base 112 n (by decide) hn
  have input := saved_distance (fullStack s).base 80 n (by decide) hn
  rw [show 80#64 + 32#64 = BitVec.ofNat 64 112 from rfl]
  have accumOutside : 32 ≤ (((fullStack s).base + BitVec.ofNat 64 (152 + n)) -
      ((fullStack s).base + BitVec.ofNat 64 112)).toNat := by rw [accum]; omega
  have inputOutside : 32 ≤ (((fullStack s).base + BitVec.ofNat 64 (152 + n)) -
      ((fullStack s).base + BitVec.ofNat 64 80)).toNat := by rw [input]; omega
  rw [writeWords_outside _ _ _ _ _ accumOutside, writeWords_outside _ _ _ _ _ inputOutside]

theorem ready_saved {a : Authority} {s current : Cpu} (r : EntryRegions a s) (live : s.ms = none)
    (stack : current.regs.get .rsp = callerStack s 72#64) (dest : current.regs.get .rbx = s.regs.get .rdi)
    (currentLive : current.ms = none)
    (loopFrame : ∀ p, OutsideLoop (callerStack s 72#64) p →
      (byteView current.mem).cells p = (byteView (entryHead s).mem).cells p)
    (i : Fin 6) :
    (Crypto.ChaCha20.X86_64.execute finishBody current).mem.readSize .q
      (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  let ready := Crypto.ChaCha20.X86_64.execute finishBody current
  have written : ready.mem = Crypto.X25519.Mul.X86_64.writes current.mem (s.regs.get .rdi) (nthWord (accumulator current)) 4 := by
    have h := (finish_effect current currentLive (finish_separation r stack dest)).1
    simpa only [dest] using h
  have same : ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (entryState s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    let n := savedOffset i + j.val
    have fits : n < 48 := by dsimp [n, savedOffset]; have := i.isLt; have := j.isLt; omega
    have position : savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val =
        (fullStack s).base + BitVec.ofNat 64 (152 + n) := by
      rw [saved_area]
      change (fullStack s).base + BitVec.ofNat 64 152 + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val = _
      simp only [BitVec.add_assoc, BitVec.ofNat_add, n]
    rw [position]
    have inStack := caller_region_contains_offset _ r.stack_valid (152 + n) (by change _ < 200; omega)
    have outside : ¬(resultRegion s).Contains ((fullStack s).base + BitVec.ofNat 64 (152 + n)) :=
      fun inside => r.resultApart _ ⟨inStack, inside⟩
    have writable := caller_outside_delta _ r.resultValid _ outside
    rw [written, writes_byteView, writeWords_outside _ _ _ _ _ writable]
    exact (loopFrame _ (saved_path_outside s _ n fits rfl)).trans (initialization_saves_cell r live n fits)
  have pushed : (entryState s).mem = (Crypto.HMACSHA256.X86_64.enteredFrame .entry s).mem :=
    (entered_caller_state s 72#64 4).2.2.2.trans (frame_saved_memory .entry s).symm
  change ready.mem.readSize .q _ = _
  rw [same, pushed]
  exact frame_saved_word .entry s i

end Crypto.X25519.Invert.X86_64
