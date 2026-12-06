import Proofs.Ed25519PublicKey.X86PointSelectResult
import Proofs.Ed25519PublicKey.X86PointLocalResult

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (address_delta)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)

def selectedFieldWord (s : Cpu) (pick : Bool) (i : Nat) :=
  s.mem.readSize .q (s.regs.get .rsp + wordOffset i + if pick then 128#64 else 0#64)

structure SelectLoopPlacement (s : Cpu) (pick : Bool) : Prop where
  live : s.ms = none
  canonicalPC : canonical s.rip = true
  initial : s.regs.get .rcx = 0#64
  mask : s.regs.get .rdx = if pick then -1#64 else 0#64

structure SelectPrefixView (s out : Cpu) (n : Nat) (pick : Bool) : Prop where
  memory : byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsp) (selectedFieldWord s pick) n
  cursor : out.regs.get .rcx = wordOffset n
  mask : out.regs.get .rdx = s.regs.get .rdx
  index : out.regs.get .r12 = s.regs.get .r12
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  pc : out.rip = s.rip + (if n < 16 then 0#64 else 38#64)
  preserves : ∀ r : GPR, r ≠ .rax → r ≠ .rsi → r ≠ .rcx → out.regs.get r = s.regs.get r

private theorem freshWord (s : Cpu) (pick : Bool) (n : Nat) (fit : n < 16) (addend : Nat) (tail : addend ≤ 128) :
    (writeWords (byteView s.mem) (s.regs.get .rsp) (selectedFieldWord s pick) n).read64
      (s.regs.get .rsp + wordOffset n + BitVec.ofNat 64 addend) =
    (byteView s.mem).read64 (s.regs.get .rsp + wordOffset n + BitVec.ofNat 64 addend) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem selectPrefix_effect (s : Cpu) (pick : Bool) (ready : SelectLoopPlacement s pick) (n : Nat)
    (bound : n ≤ 16) : SelectPrefixView s (selectPrefix s n) n pick := by
  induction n with
  | zero => exact ⟨rfl, ready.initial, rfl, rfl, rfl, ready.live, by simp [selectPrefix], fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let mid := selectPrefix s n
    let i : Fin 16 := ⟨n, by omega⟩
    have prev := ih (by omega)
    have a : selectedAddress mid = s.regs.get .rsp + wordOffset n := by rw [selectedAddress, prev.stack, prev.cursor]
    have b : alternativeAddress mid = s.regs.get .rsp + wordOffset n + 128#64 := by
      rw [alternativeAddress, prev.stack, prev.cursor]
    have branch : canonical mid.rip = true := by
      rw [prev.pc, if_pos (by omega : n < 16), BitVec.add_zero]
      exact ready.canonicalPC
    have step := selectWord_effect mid i pick prev.live (prev.mask.trans ready.mask) prev.cursor branch
    have current : mid.mem.readSize .q (if pick then alternativeAddress mid else selectedAddress mid) =
        selectedFieldWord s pick n := by
      rw [a, b, byteView_read64, prev.memory, selectedFieldWord, byteView_read64]
      cases pick
      · simpa using freshWord s false n (by omega) 0 (by decide)
      · exact freshWord s true n (by omega) 128 (by decide)
    change SelectPrefixView s (run mulSelectWord mid) (n + 1) pick
    refine ⟨?_, step.cursor, step.mask.trans prev.mask, step.index.trans prev.index, step.stack.trans prev.stack,
      step.live, ?_, ?_⟩
    · rw [step.mem, current, a, byteView_write64, prev.memory, wordOffset]
      rfl
    · rw [step.pc, prev.pc, if_pos (by omega : n < 16), BitVec.add_zero]
      by_cases branch : n + 1 < 16 <;> simp [i, branch]

    · intro r ax si cx
      exact (step.preserves r ax si cx).trans (prev.preserves r ax si cx)

theorem selectPrefix_word (s : Cpu) (pick : Bool) (access : SelectLoopPlacement s pick) (i : Fin 16) :
    (selectPrefix s 16).mem.readSize .q (s.regs.get .rsp + wordOffset i.val) = selectedFieldWord s pick i.val := by
  rw [byteView_read64, (selectPrefix_effect s pick access 16 (by decide)).memory, wordOffset]
  exact writeWords_word _ _ _ 16 i.val i.isLt (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem selectPrefix_field (s : Cpu) (b : Bool) (ready : SelectLoopPlacement s b) (i : Fin 4) :
    fieldAt (selectPrefix s 16) (s.regs.get .rsp + BitVec.ofNat 64 (32 * i.val)) =
      fieldAt s (s.regs.get .rsp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val)) := by
  have word (j : Fin 4) :
      (selectPrefix s 16).mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j.val)) =
        s.mem.readSize .q (s.regs.get .rsp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j.val)) := by
    let k : Fin 16 := ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    have observed := selectPrefix_word s b ready k
    have off : wordOffset k.val = BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j.val) := by
      unfold wordOffset
      rw [← BitVec.ofNat_add]
      congr 1
      dsimp only [k]
      omega
    rw [selectedFieldWord, off] at observed
    have rhs : ∀ d : BitVec 64,
        s.regs.get .rsp + d + (if b then 128#64 else 0#64) = s.regs.get .rsp + (if b then 128#64 else 0#64) + d := by
      intro d
      ac_rfl
    rw [rhs] at observed
    simpa only [BitVec.add_assoc] using observed
  have a : (selectPrefix s 16).mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (32 * i.val)) =
      s.mem.readSize .q (s.regs.get .rsp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val)) := by
    simpa using word 0
  unfold fieldAt memoryWords
  have x : (selectPrefix s 16).mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (32 * i.val) + 8#64) =
      s.mem.readSize .q (s.regs.get .rsp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val) + 8#64) := word 1
  have y : (selectPrefix s 16).mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (32 * i.val) + 16#64) =
      s.mem.readSize .q (s.regs.get .rsp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val) + 16#64) := word 2
  have z : (selectPrefix s 16).mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (32 * i.val) + 24#64) =
      s.mem.readSize .q (s.regs.get .rsp + (if b then 128#64 else 0#64) + BitVec.ofNat 64 (32 * i.val) + 24#64) := word 3
  change (⟨(selectPrefix s 16).mem.readSize .q _, (selectPrefix s 16).mem.readSize .q (_ + 8#64),
    (selectPrefix s 16).mem.readSize .q (_ + 16#64), (selectPrefix s 16).mem.readSize .q (_ + 24#64)⟩ :
    Crypto.X25519.Add.Words).bytes = _
  rw [a, x, y, z]
  rfl

attribute [local irreducible] fieldAt

theorem selectPrefix_point (s : Cpu) (b : Bool) (ready : SelectLoopPlacement s b) :
    pointAt (selectPrefix s 16) (s.regs.get .rsp) = pointAt s (s.regs.get .rsp + if b then 128#64 else 0#64) := by
  have x : fieldAt (selectPrefix s 16) (s.regs.get .rsp) = fieldAt s (s.regs.get .rsp + if b then 128#64 else 0#64) := by
    simpa using selectPrefix_field s b ready 0
  have y : fieldAt (selectPrefix s 16) (s.regs.get .rsp + 32) = fieldAt s (s.regs.get .rsp + (if b then 128#64 else 0#64) + 32) :=
    selectPrefix_field s b ready 1
  have z : fieldAt (selectPrefix s 16) (s.regs.get .rsp + 64) = fieldAt s (s.regs.get .rsp + (if b then 128#64 else 0#64) + 64) :=
    selectPrefix_field s b ready 2
  have t : fieldAt (selectPrefix s 16) (s.regs.get .rsp + 96) = fieldAt s (s.regs.get .rsp + (if b then 128#64 else 0#64) + 96) :=
    selectPrefix_field s b ready 3
  simp only [pointAt, x, y, z, t]

end Crypto.Ed25519.PublicKey.X86_64
