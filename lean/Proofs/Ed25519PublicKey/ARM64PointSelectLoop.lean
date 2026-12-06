import Proofs.Ed25519PublicKey.ARM64PointSelect

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside
  writeWords_canRead writeWords_canWrite read64_eq_of_cells)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def selectPrefix (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => selectWord (selectPrefix s n)

def selectedFieldWord (s : Arm64.State) (bit : Bool) (i : Nat) :=
  s.mem.read64 (s.sp + wordOffset i + if bit then 128#64 else 0#64)

structure SelectInput (s : Arm64.State) (bit : Bool) : Prop where
  aligned : s.spAligned = true
  initial : s.readReg64 .x10 = 0#64
  mask : s.readReg64 .x9 = if bit then -1#64 else 0#64
  readable : ∀ i : Fin 16, s.mem.canRead (s.sp + wordOffset i.val) 8 = true
  right : ∀ i : Fin 16, s.mem.canRead (s.sp + (wordOffset i.val + 128#64)) 8 = true
  write : ∀ i : Fin 16, s.mem.canWrite (s.sp + wordOffset i.val) 8 = true

structure SelectPrefixView (s out : Arm64.State) (n : Nat) (bit : Bool) : Prop where
  memory : out.mem = writeWords s.mem s.sp (selectedFieldWord s bit) n
  cursor : out.readReg64 .x10 = wordOffset n
  mask : out.readReg64 .x9 = s.readReg64 .x9
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  index : out.readReg64 .x21 = s.readReg64 .x21
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + (if n < 16 then 0#64 else 40#64)

private theorem freshWord (s : Arm64.State) (bit : Bool) (n : Nat) (fit : n < 16) (addend : Nat) (tail : addend ≤ 128) :
    (writeWords s.mem s.sp (selectedFieldWord s bit) n).read64 (s.sp + wordOffset n + BitVec.ofNat 64 addend) =
      s.mem.read64 (s.sp + wordOffset n + BitVec.ofNat 64 addend) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem selectPrefix_effect (s : Arm64.State) (bit : Bool) (ready : SelectInput s bit) (n : Nat) (bound : n ≤ 16) :
    SelectPrefixView s (selectPrefix s n) n bit := by
  induction n with
  | zero =>
    exact ⟨rfl, ready.initial, rfl, rfl, rfl, rfl, rfl, by simp [selectPrefix]⟩
  | succ n ih =>
    let mid := selectPrefix s n
    let i : Fin 16 := ⟨n, by omega⟩
    have prev := ih (by omega)
    have a : selectAddress mid = s.sp + wordOffset n := by rw [selectAddress, prev.stack, prev.cursor]
    have b : selectOther mid = s.sp + (wordOffset n + 128#64) := by rw [selectOther, prev.stack, prev.cursor]
    have permissions : SelectGrant mid := by
      constructor
      · unfold Arm64.State.spAligned
        rw [prev.stack]
        exact ready.aligned
      · rw [a, prev.memory]
        exact writeWords_canRead _ _ _ _ _ _ (ready.readable i)
      · rw [b, prev.memory]
        exact writeWords_canRead _ _ _ _ _ _ (ready.right i)
      · rw [a, prev.memory, writeWords_canWrite]
        exact ready.write i
    have step := selectWord_effect mid i bit permissions prev.cursor (prev.mask.trans ready.mask)
    have current : mid.mem.read64 (if bit then selectOther mid else selectAddress mid) =
        selectedFieldWord s bit n := by
      rw [a, b, prev.memory]
      cases bit
      · have read := freshWord s false n (by omega) 0 (by decide)
        simpa [selectedFieldWord] using read
      · have read := freshWord s true n (by omega) 128 (by decide)
        simpa [selectedFieldWord, BitVec.add_assoc] using read
    change SelectPrefixView s (selectWord mid) (n + 1) bit
    refine ⟨?_, step.cursor, step.mask.trans prev.mask, step.scalar.trans prev.scalar,
      step.index.trans prev.index, step.stack.trans prev.stack, step.status.trans prev.status, ?_⟩
    · rw [step.mem, current, a, prev.memory, wordOffset]
      rfl
    · rw [step.pc, prev.pc, if_pos (by omega : n < 16), BitVec.add_zero]

theorem selectPrefix_word (s : Arm64.State) (bit : Bool) (ready : SelectInput s bit) (i : Fin 16) :
    (selectPrefix s 16).mem.read64 (s.sp + wordOffset i.val) = selectedFieldWord s bit i.val := by
  rw [(selectPrefix_effect s bit ready 16 (by decide)).memory, wordOffset]
  exact writeWords_word _ _ _ 16 i.val i.isLt (by decide)

end Crypto.Ed25519.PublicKey.ARM64
