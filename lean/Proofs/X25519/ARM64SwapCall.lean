import Proofs.X25519.ARM64Calls
import Proofs.X25519.ARM64FieldImage
import Proofs.X25519Cswap.ARM64Baseline
import Proofs.ARM64.ImportedDisclosure

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay fragment_replay)
open Crypto.X25519Cswap (fieldRegion wordOffset memoryWord FieldRegions maskWord)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.Baseline (Region)
open Crypto.X25519.Invert.ARM64 (translated_difference)

def exchangeSlots (words : FieldImage) (left right : Slot) (swap : Bool) : FieldImage :=
  if swap then (words.store left (words right)).store right (words left) else words

theorem absent_from_slot {sp : BitVec 64} {read dest : Slot} (different : read ≠ dest)
    {i : Nat} (bound : i < 32) :
    ¬ (fieldRegion (sp + BitVec.ofNat 64 dest.offset)).Contains
      (sp + BitVec.ofNat 64 (read.offset + i)) := by
  intro hit
  obtain ⟨offset, position⟩ := disclosure_region_offset _ _ hit
  change sp + BitVec.ofNat 64 (read.offset + i) =
    sp + BitVec.ofNat 64 dest.offset + BitVec.ofNat 64 offset.val at position
  have delta : ((sp + BitVec.ofNat 64 (read.offset + i)) -
    (sp + BitVec.ofNat 64 dest.offset)).toNat = offset.val := by
    rw [position, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h := offset.isLt
    change offset.val < 32 at h
    omega
  rw [translated_difference] at delta
  have outside := offset_outside read dest different bound
  rw [delta] at outside
  exact Nat.not_lt_of_ge outside offset.isLt

private theorem readWords_eq_of_words {memoryA memoryB : Arm64.Memory} {a b : BitVec 64}
    (words : ∀ i : Fin 4, memoryWord memoryA a i.val = memoryWord memoryB b i.val) :
    readWords memoryA a = readWords memoryB b := by
  have lo : memoryA.read64 a = memoryB.read64 b := by
    simpa only [memoryWord, wordOffset, Fin.val_zero, Nat.mul_zero, BitVec.add_zero] using words 0
  have ml : memoryA.read64 (a + 8) = memoryB.read64 (b + 8) := words 1
  have mh : memoryA.read64 (a + 16) = memoryB.read64 (b + 16) := words 2
  have hi : memoryA.read64 (a + 24) = memoryB.read64 (b + 24) := words 3
  simp only [readWords, lo, ml, mh, hi]

theorem swap_slots {before called out : Arm64.State} {left right : Slot} {swap : Bool}
    (different : left ≠ right) (mem : called.mem = before.mem) (sp : called.sp = before.sp)
    (arguments : (CallPlan.swap left right).arguments before called)
    (effect : Crypto.X25519Cswap.ARM64.SerialResult called swap out) :
    fieldImage out.mem out.sp = exchangeSlots (fieldImage before.mem before.sp) left right swap := by
  obtain ⟨⟨arg0, arg1⟩, _⟩ := arguments
  change called.readReg64 .x0 = before.sp + BitVec.ofNat 64 left.offset at arg0
  change called.readReg64 .x1 = before.sp + BitVec.ofNat 64 right.offset at arg1
  have stack := effect.stack.trans sp
  rw [stack]
  funext slot
  by_cases isLeft : slot = left
  · subst slot
    have step (i : Fin 4) := effect.left i
    simp only [Crypto.X25519Cswap.ARM64.referenceOutput, Crypto.Reference.x25519Cswap,
      arg0, arg1, mem] at step
    cases swap with
    | false =>
      have unchanged := readWords_eq_of_words (fun i => by simpa only [if_false] using step i)
      simp only [exchangeSlots, Bool.false_eq_true, if_false, fieldImage, unchanged]
    | true =>
      have switched := readWords_eq_of_words (fun i => by simpa only [if_true] using step i)
      simp only [exchangeSlots, if_true, FieldImage.store, if_neg different,
        fieldImage, switched]
  · by_cases isRight : slot = right
    · subst slot
      have step (i : Fin 4) := effect.right i
      simp only [Crypto.X25519Cswap.ARM64.referenceOutput, Crypto.Reference.x25519Cswap,
        arg0, arg1, mem] at step
      cases swap with
      | false =>
        have unchanged := readWords_eq_of_words (fun i => by simpa only [if_false] using step i)
        simp only [exchangeSlots, Bool.false_eq_true, if_false, fieldImage, unchanged]
      | true =>
        have switched := readWords_eq_of_words (fun i => by simpa only [if_true] using step i)
        simp only [exchangeSlots, if_true, FieldImage.store, fieldImage, switched]
    · have same (i : Nat) (inside : i < 32) :
          out.mem.cells (before.sp + BitVec.ofNat 64 (slot.offset + i)) =
            before.mem.cells (before.sp + BitVec.ofNat 64 (slot.offset + i)) := by
        rw [← mem]
        apply effect.frame
        · rw [arg0]; exact absent_from_slot isLeft inside
        · rw [arg1]; exact absent_from_slot isRight inside
      have unchanged := slotWords_of_cells before.mem out.mem before.sp slot same
      cases swap <;> simp [exchangeSlots, FieldImage.store, isLeft, isRight, fieldImage, unchanged]

theorem swap_call {base : BitVec 64} {before called : Arm64.State} {left right : Slot} {swap : Bool}
    (pc : called.pc = base) (running : called.status = .Running)
    (loaded : (Crypto.X25519Cswap.ARM64.image base).CodeLoaded called.mem)
    (mem : called.mem = before.mem) (sp : called.sp = before.sp) (apart : left ≠ right)
    (arguments : (CallPlan.swap left right).arguments before called)
    (access : Crypto.X25519Cswap.ARM64.FieldAccess called)
    (mask : called.readReg64 .x2 = maskWord swap) :
    let out := Crypto.X25519Cswap.ARM64.execute called
    (∃ events, Replay (Crypto.X25519Cswap.ARM64.image base) called
      Crypto.X25519Cswap.ARM64.code events out) ∧
    Crypto.X25519Cswap.ARM64.SerialResult called swap out ∧
    fieldImage out.mem out.sp = exchangeSlots (fieldImage before.mem before.sp) left right swap := by
  have effect := Crypto.X25519Cswap.ARM64.serial_result called swap access running mask
  have alignedPC : called.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  have executed := fragment_replay Crypto.X25519Cswap.ARM64.image_checked alignedPC loaded effect.live
  exact ⟨executed, effect, swap_slots apart mem sp arguments effect⟩

def swapPrepared (i : Fin 24) (s : Arm64.State) : Arm64.State :=
  callee i (runDecoded (planAt i).prepare s)

structure InvokedSwap (base : BitVec 64) (i : Fin 24) (left right : Slot) (swap : Bool)
    (before out : Arm64.State) : Prop where
  first : planAt i = .swap left right
  trace : ∃ ready prepEvents bodyEvents, Replay (image base) before (planAt i).prepare prepEvents ready ∧
    Replay (image base) ready [callInstr i] [instructionObservation (callInstr i) ready] (callee i ready) ∧
    Replay (Crypto.X25519Cswap.ARM64.image (base + BitVec.ofNat 64 (routineOffset .cswap)))
      (callee i ready) Crypto.X25519Cswap.ARM64.code bodyEvents out
  effect : Crypto.X25519Cswap.ARM64.SerialResult (swapPrepared i before) swap out
  output : fieldImage out.mem out.sp = exchangeSlots (fieldImage before.mem before.sp) left right swap
  returned : out.pc = base + BitVec.ofNat 64 (siteAt i) + 4

theorem invoke_swap {base : BitVec 64} {s : Arm64.State} (i : Fin 24) {left right : Slot} (swap : Bool)
    (plan : planAt i = .swap left right) (apart : left ≠ right)
    (pc : s.pc = base + BitVec.ofNat 64 (prepareOffset i)) (live : s.status = .Running)
    (top : (image base).CodeLoaded s.mem)
    (linked : (Crypto.X25519Cswap.ARM64.image (base + BitVec.ofNat 64 (routineOffset .cswap))).CodeLoaded s.mem)
    (access : Crypto.X25519Cswap.ARM64.FieldAccess (swapPrepared i s))
    (mask : s.readReg64 .x19 = maskWord swap) :
    ∃ out, InvokedSwap base i left right swap s out := by
  let ready := runDecoded (planAt i).prepare s
  let entered := swapPrepared i s
  let out := Crypto.X25519Cswap.ARM64.execute entered
  obtain ⟨prepEvents, entry, arg, position⟩ := prepared_replay i pc top live
  obtain ⟨_, prepSP, prepMem, prepStatus, _⟩ := (planAt i).prepare_effect s
  obtain ⟨ret, a0, a1, a2, calleeSP, calleeMem, calleeStatus⟩ := callee_registers i ready
  have call := call_replay i position (prepMem.symm ▸ top) (prepStatus.trans live)
  have destPC : entered.pc = base + BitVec.ofNat 64 (routineOffset .cswap) := by
    have exactPC := call_target position
    change entered.pc = _ at exactPC
    rw [plan] at exactPC
    exact exactPC
  have calleeLive := calleeStatus.trans (prepStatus.trans live)
  have memory := calleeMem.trans prepMem
  have stack := calleeSP.trans prepSP
  have arguments : (CallPlan.swap left right).arguments s entered := by
    have prepared : (planAt i).arguments s ready := arg
    rw [plan] at prepared
    obtain ⟨⟨x0, x1⟩, x2⟩ := prepared
    exact ⟨⟨a0.trans x0, a1.trans x1⟩, a2.trans x2⟩
  have maskArg := arguments.2.trans mask
  obtain ⟨⟨bodyEvents, body⟩, effect, fields⟩ := swap_call destPC calleeLive (memory.symm ▸ linked)
    memory stack apart arguments access maskArg
  exact ⟨out, plan, ⟨ready, prepEvents, bodyEvents, entry, call, body⟩, effect, fields,
    effect.returns.trans (ret.trans (congrArg (· + 4) position))⟩

end Crypto.X25519.Ladder.ARM64
