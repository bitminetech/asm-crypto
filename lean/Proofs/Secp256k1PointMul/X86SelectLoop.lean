import Proofs.Secp256k1PointMul.X86Select
import Proofs.Secp256k1PointMul.X86WorkReplay

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event byteView byteView_read64 byteView_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

def selectPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => execute select (selectPrefix s n)

def selectTrace (s : Cpu) : Nat → List Event
  | 0 => []
  | n + 1 => selectTrace s n ++ parentTrace select (selectPrefix s n)

def selectedFieldWord (s : Cpu) (bit : Bool) (i : Nat) :=
  (byteView s.mem).read64 (s.regs.get .rsp + BitVec.ofNat 64 (8 * i) + if bit then 96#64 else 0#64)

structure SelectPrefixView (s out : Cpu) (n : Nat) (bit : Bool) : Prop where
  memory : byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsp) (selectedFieldWord s bit) n
  cursor : out.regs.get .rcx = BitVec.ofNat 64 n
  mask : out.regs.get .rax = s.regs.get .rax
  pc : out.rip = s.rip + (if n < 12 then 0#64 else 29#64)
  live : out.ms = none
  frame : ∀ r, r ≠ .rdx → r ≠ .rsi → r ≠ .rcx → out.regs.get r = s.regs.get r

private theorem fresh_word (s : Cpu) (bit : Bool) (n : Nat) (fit : n < 12) (extra : Nat) (bound : extra ≤ 96) :
    (writeWords (byteView s.mem) (s.regs.get .rsp) (selectedFieldWord s bit) n).read64
      (s.regs.get .rsp + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 extra) =
    (byteView s.mem).read64 (s.regs.get .rsp + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 extra) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

theorem selector_address {s : Cpu} {i : Fin 12}
    (cursor : s.regs.get .rcx = BitVec.ofNat 64 i.val) :
    selectAddress s = s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val) := by
  unfold selectAddress
  rw [cursor, BitVec.ofNat_mul, BitVec.mul_comm 8#64]

theorem word_grants {base : Val} {a : Authority} {s : Cpu} (w : Work base a s)
    (i : Fin 12) (cursor : s.regs.get .rcx = BitVec.ofNat 64 i.val) (extra : Nat) (bound : extra ≤ 96) :
    let p := selectAddress s + BitVec.ofNat 64 extra
    (∀ b, DataByte ⟨false, p, 8⟩ b → canonical b = true ∧ a.readable b) ∧
    (∀ b, DataByte ⟨true, p, 8⟩ b → canonical b = true ∧ a.writable b) := by
  let off := 568 + 8 * i.val + extra
  have fits : off + 8 ≤ 856 := by unfold off; have := i.isLt; omega
  have r := read_slot w off 8 fits
  have wr := write_slot w off 8 fits
  have addr : (Crypto.HMACSHA256.regionSlice (workspace s) off 8).base =
      selectAddress s + BitVec.ofNat 64 extra := by
    rw [slot, selector_address cursor]
    unfold off
    simp only [BitVec.ofNat_add]
    change s.regs.get .rsp - 568#64 + (568#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 extra) = _
    bv_omega
  constructor <;> rintro _ ⟨j, h, rfl⟩
  · apply r.grant
    rw [← addr]
    exact caller_region_contains_offset _ r.valid j h
  · apply wr.grant
    rw [← addr]
    exact caller_region_contains_offset _ wr.valid j h

theorem select_prefix {base : Val} {a : Authority} (s : Cpu) (bit : Bool) (w : Work base a s)
    (pc : s.rip = base + 344#64) (cursor : s.regs.get .rcx = 0#64)
    (maskValue : s.regs.get .rax = if bit then -1#64 else 0#64) (n : Nat) (bound : n ≤ 12) :
    LinkedReplay (family base) a s (selectTrace s n) (selectPrefix s n) ∧
    SelectPrefixView s (selectPrefix s n) n bit := by
  induction n with
  | zero => exact ⟨.nil _, ⟨rfl, cursor, rfl, by simp [selectPrefix], w.live, fun _ _ _ _ => rfl⟩⟩
  | succ n ih =>
    let mid := selectPrefix s n
    let i : Fin 12 := ⟨n, by omega⟩
    obtain ⟨path, prev⟩ := ih (by omega)
    have stack : mid.regs.get .rsp = s.regs.get .rsp := prev.frame _ (by decide) (by decide) (by decide)
    have ready := w.after_replay path stack prev.live
    have counter : mid.regs.get .rcx = BitVec.ofNat 64 i.val := prev.cursor
    have start : mid.rip = base + 344#64 := by
      rw [prev.pc, if_pos (by omega : n < 12), BitVec.add_zero, pc]
    have left := word_grants ready i counter 0 (by decide)
    have right := word_grants ready i counter 96 (by decide)
    have leftRead : ∀ p, DataByte ⟨false, selectAddress mid, 8⟩ p → canonical p = true ∧ a.readable p := by
      simpa only [BitVec.add_zero] using left.1
    have leftWrite : ∀ p, DataByte ⟨true, selectAddress mid, 8⟩ p → canonical p = true ∧ a.writable p := by
      simpa only [BitVec.add_zero] using left.2
    have rightRead : ∀ p, DataByte ⟨false, selectOther mid, 8⟩ p → canonical p = true ∧ a.readable p := right.1
    obtain ⟨step, selected⟩ := select_replay ready start i bit counter (prev.mask.trans maskValue) leftRead rightRead leftWrite
    have addr : selectAddress mid = s.regs.get .rsp + BitVec.ofNat 64 (8 * n) := by
      rw [selector_address counter, stack]
    have value :
        mid.mem.readSize .q (if bit then selectOther mid else selectAddress mid) =
          selectedFieldWord s bit n := by
      rw [byteView_read64, selectOther, addr, prev.memory]
      cases bit
      · simpa [selectedFieldWord] using fresh_word s false n (by omega) 0 (by decide)
      · simpa [selectedFieldWord] using fresh_word s true n (by omega) 96 (by decide)
    change LinkedReplay (family base) a s (selectTrace s n ++ _) (execute select mid) ∧
      SelectPrefixView s (execute select mid) (n + 1) bit
    refine ⟨path.append step, ⟨?_, selected.cursor, selected.mask.trans prev.mask, ?_, selected.live,
      fun r a b c => (selected.frame r a b c).trans (prev.frame r a b c)⟩⟩
    · rw [selected.memory, value, addr, byteView_write64, prev.memory]
      rfl
    · rw [selected.pc, prev.pc, if_pos (by omega : n < 12), BitVec.add_zero]

end Crypto.Secp256k1.PointMul.X86_64
