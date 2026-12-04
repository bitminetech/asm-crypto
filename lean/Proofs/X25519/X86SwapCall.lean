import Proofs.X25519.X86Work
import Proofs.X25519.ARM64SwapCall
import Proofs.X25519Cswap.X86Replay

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_write64 savedReg)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.Poly1305.X86_64 (Replay loaded CodeAuthority)
open Crypto.X25519Cswap (fieldRegion wordOffset memoryWord maskWord)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Ladder.ARM64 (exchangeSlots absent_from_slot)
open Crypto.ARM64.Imported

private theorem readWords_eq_of_words {memoryA memoryB : Arm64.Memory} {a b : BitVec 64}
    (words : ∀ i : Fin 4, memoryWord memoryA a i.val = memoryWord memoryB b i.val) :
    readWords memoryA a = readWords memoryB b := by
  have lo : memoryA.read64 a = memoryB.read64 b := by
    simpa only [memoryWord, wordOffset, Fin.val_zero, Nat.mul_zero, BitVec.add_zero] using words 0
  have ml : memoryA.read64 (a + 8) = memoryB.read64 (b + 8) := words 1
  have mh : memoryA.read64 (a + 16) = memoryB.read64 (b + 16) := words 2
  have hi : memoryA.read64 (a + 24) = memoryB.read64 (b + 24) := words 3
  simp only [readWords, lo, ml, mh, hi]

private theorem swap_slots {before called out : Cpu} {left right : Slot} {swap : Bool}
    (different : left ≠ right)
    (arg0 : called.regs.get .rdi = before.regs.get .rsp + BitVec.ofNat 64 left.offset)
    (arg1 : called.regs.get .rsi = before.regs.get .rsp + BitVec.ofNat 64 right.offset)
    (stack : out.regs.get .rsp = before.regs.get .rsp)
    (effect : Crypto.X25519Cswap.X86_64.SerialResult called swap out) :
    fieldImage out = exchangeSlots (ARM64.fieldImage (byteView called.mem) (before.regs.get .rsp)) left right swap := by
  unfold fieldImage
  rw [stack]
  funext slot
  by_cases isLeft : slot = left
  · subst slot
    have step (i : Fin 4) := effect.left i
    simp only [Crypto.X25519Cswap.X86_64.referenceOutput, Crypto.Reference.x25519Cswap,
      arg0, arg1] at step
    cases swap with
    | false =>
      have unchanged := readWords_eq_of_words (fun i => by simpa only [if_false] using step i)
      simp only [exchangeSlots, Bool.false_eq_true, if_false, ARM64.fieldImage, unchanged]
    | true =>
      have switched := readWords_eq_of_words (fun i => by simpa only [if_true] using step i)
      simp only [exchangeSlots, if_true, FieldImage.store, if_neg different,
        ARM64.fieldImage, switched]
  · by_cases isRight : slot = right
    · subst slot
      have step (i : Fin 4) := effect.right i
      simp only [Crypto.X25519Cswap.X86_64.referenceOutput, Crypto.Reference.x25519Cswap,
        arg0, arg1] at step
      cases swap with
      | false =>
        have unchanged := readWords_eq_of_words (fun i => by simpa only [if_false] using step i)
        simp only [exchangeSlots, Bool.false_eq_true, if_false, ARM64.fieldImage, unchanged]
      | true =>
        have switched := readWords_eq_of_words (fun i => by simpa only [if_true] using step i)
        simp only [exchangeSlots, if_true, FieldImage.store, ARM64.fieldImage, switched]
    · have same (i : Nat) (inside : i < 32) :
          (byteView out.mem).cells (before.regs.get .rsp + BitVec.ofNat 64 (slot.offset + i)) =
            (byteView called.mem).cells (before.regs.get .rsp + BitVec.ofNat 64 (slot.offset + i)) := by
        have equal := effect.frame (before.regs.get .rsp + BitVec.ofNat 64 (slot.offset + i))
          (by rw [arg0]; exact absent_from_slot isLeft inside)
          (by rw [arg1]; exact absent_from_slot isRight inside)
        change (Arm64.Memory.ofFn out.mem.read).cells _ = (Arm64.Memory.ofFn called.mem.read).cells _
        simp only [Arm64.Memory.ofFn, equal]
      have unchanged := ARM64.slotWords_of_cells (byteView called.mem) (byteView out.mem) (before.regs.get .rsp) slot same
      cases swap <;> simp [exchangeSlots, FieldImage.store, isLeft, isRight, ARM64.fieldImage, unchanged]

structure SwapCall (base : Val) (i : Fin 24) (left right : Slot) (swap : Bool) (s out : Cpu) : Prop where
  setup : CallEffect base i s
  sp : out.regs.get .rsp = s.regs.get .rsp
  pc : out.rip = base + BitVec.ofNat 64 (callOffset i) + 5#64
  live : out.ms = none
  saved : ∀ j : Fin 6, out.regs.get (savedReg j) = s.regs.get (savedReg j)
  cells : ∀ p : Val,
    (∀ slot : Slot, 32 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 slot.offset)).toNat) →
    80 ≤ (p - (s.regs.get .rsp - 80#64)).toNat → (byteView out.mem).cells p = (byteView s.mem).cells p
  values : fieldImage out = exchangeSlots (fieldImage s) left right swap

theorem invoke_swap {base : Val} {i : Fin 24} {s : Cpu} {left right : Slot} {swap : Bool} {authority : Authority}
    (effect : CallEffect base i s) (distinct : left ≠ right)
    (plan : argumentsAt i = ⟨.cswap, [left, right], true⟩)
    (selected : s.regs.get .rbx = maskWord swap)
    (returnTarget : canonical (base + BitVec.ofNat 64 (callOffset i) + 5#64) = true)
    (code : loaded Crypto.X25519Cswap.X86_64.instructions (calleeAddress base i) (called i s))
    (rights : CodeAuthority Crypto.X25519Cswap.X86_64.instructions (calleeAddress base i) authority)
    (access : Crypto.X25519Cswap.X86_64.Access authority (called i s)) :
    let out := execute Crypto.X25519Cswap.X86_64.code (called i s)
    SwapCall base i left right swap s out ∧ ∃ events,
      Replay Crypto.X25519Cswap.X86_64.instructions (calleeAddress base i) authority (called i s)
        Crypto.X25519Cswap.X86_64.code events out := by
  let c := called i s
  have arg0 : c.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 left.offset :=
    effect.pointers 0 left (by rw [plan]; rfl)
  have arg1 : c.regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 right.offset :=
    effect.pointers 1 right (by rw [plan]; rfl)
  have mask := (effect.mask (by rw [plan])).trans selected
  have ret := effect.link.symm ▸ returnTarget
  have result := Crypto.X25519Cswap.X86_64.serial_result c swap access.toGeometry effect.live mask ret
  have run := Crypto.X25519Cswap.X86_64.native authority c swap access effect.nativePC effect.live mask ret code rights
  have stack := result.stack.trans ((congrArg (· + 8#64) effect.stack).trans (BitVec.sub_add_cancel _ _))
  have values := swap_slots distinct arg0 arg1 stack result
  have prior : ARM64.fieldImage (byteView c.mem) (s.regs.get .rsp) = fieldImage s := by
    rw [show c.mem = _ from effect.memory, call_word_outside]
    rfl
  refine ⟨⟨effect, stack, result.returns.trans effect.link, result.live, ?_, ?_, ?_⟩, run⟩
  · intro j
    have saved : ∀ j : Fin 6, savedReg j ∈ ([.rbp, .rbx, .r12, .r13, .r14, .r15] : List GPR) := by intro j; obtain ⟨j, hi⟩ := j; interval_cases j <;> simp [savedReg]
    exact (result.saved j).trans (effect.saved _ (saved j))
  · intro p outside below
    have notRegion (slot : Slot) :
        ¬ (fieldRegion (s.regs.get .rsp + BitVec.ofNat 64 slot.offset)).Contains p := by
      intro hit
      obtain ⟨j, address⟩ := disclosure_region_offset _ _ hit
      change p = s.regs.get .rsp + BitVec.ofNat 64 slot.offset + BitVec.ofNat 64 j.val at address
      have distance := outside slot
      rw [address, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt] at distance
      · exact Nat.not_lt_of_ge distance j.isLt
      · have small : j.val < 32 := j.isLt
        omega
    have data := result.frame p (by rw [arg0]; exact notRegion left) (by rw [arg1]; exact notRegion right)
    have memFrame : (byteView (execute Crypto.X25519Cswap.X86_64.code c).mem).cells p =
        (byteView c.mem).cells p := by
      change (Arm64.Memory.ofFn (execute Crypto.X25519Cswap.X86_64.code c).mem.read).cells p =
        (Arm64.Memory.ofFn c.mem.read).cells p
      simp only [Arm64.Memory.ofFn, data]
    refine memFrame.trans ?_
    rw [show c.mem = _ from effect.memory, byteView_write64]
    have introLink := writeWords_outside (byteView s.mem) (s.regs.get .rsp - 8#64)
      (fun _ => base + BitVec.ofNat 64 (callOffset i) + 5#64) 1 p (callOutside _ _ below)
    simpa only [writeWords, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] using introLink
  · rw [prior] at values
    exact values

end Crypto.X25519.Ladder.X86_64
