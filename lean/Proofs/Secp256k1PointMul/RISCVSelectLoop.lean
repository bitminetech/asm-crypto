import Proofs.Secp256k1PointMul.RISCVSelect
import Proofs.Secp256k1PointMul.RISCVWorkReplay
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.ARM64.Imported (address_delta caller_region_read caller_region_write)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Poly1305.RISCV64 (aligned_add)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def selectPrefix (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute select (selectPrefix s n)

def selectTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => selectTrace s n ++ observations select (selectPrefix s n)

def selectedFieldWord (s : CPU) (bit : Bool) (i : Nat) :=
  s.mem.read64 (s.reg 2#5 + cursorAt i + if bit then 96#64 else 0#64)

structure SelectPrefixView (s out : CPU) (n : Nat) (bit : Bool) : Prop where
  memory : out.mem = writeWords s.mem (s.reg 2#5) (selectedFieldWord s bit) n
  cursor : out.reg 6#5 = cursorAt n
  mask : out.reg 5#5 = s.reg 5#5
  frame : RegisterFrame s out
  index : out.reg 19#5 = s.reg 19#5
  pc : out.pc = s.pc + (if n < 12 then 0#64 else 38#64)

private theorem fresh_word (s : CPU) (bit : Bool) (n : Nat) (fit : n < 12) (extra : Nat) (tail : extra ≤ 96) :
    (writeWords s.mem (s.reg 2#5) (selectedFieldWord s bit) n).read64
      (s.reg 2#5 + cursorAt n + BitVec.ofNat 64 extra) =
    s.mem.read64 (s.reg 2#5 + cursorAt n + BitVec.ofNat 64 extra) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [cursorAt, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

private theorem add_zero_or_alt {base : Crypto.RISCV64.Addr} {s : CPU} (w : Work base s)
    (i : Fin 12) (other : Bool) :
    let p := s.reg 2#5 + cursorAt i.val + if other then 96#64 else 0#64
    (Access.read p .double).permitted s.mem = true ∧ (Access.write p .double).permitted s.mem = true := by
  let off := 592 + 8 * i.val + if other then 96 else 0
  have fits : off + 8 ≤ 880 := by unfold off; split <;> have := i.isLt <;> omega
  have addr : (workspace s).base + BitVec.ofNat 64 off =
      s.reg 2#5 + cursorAt i.val + (if other then 96#64 else 0#64) := by
    have sp : (workspace s).base = s.reg 2#5 - 592#64 := by
      change s.reg 2#5 + 288#64 - 880#64 = _
      bv_omega
    rw [sp]
    unfold off cursorAt
    cases other <;> simp only [Bool.false_eq_true, if_false, if_true, BitVec.ofNat_add] <;> bv_omega
  have read := caller_region_read s.mem (workspace s) w.readable.valid w.readable.read off 8 fits
  have write := caller_region_write s.mem (workspace s) w.writable.valid w.writable.write off 8 fits
  rw [addr] at read write
  have aligned : (s.reg 2#5).toNat % 8 = 0 := by have := w.aligned; omega
  have cursor : (cursorAt i.val).toNat % 8 = 0 := by
    unfold cursorAt
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    omega
  have extra : (if other then 96#64 else 0#64).toNat % 8 = 0 := by cases other <;> decide
  have position := aligned_add _ _ (aligned_add _ _ aligned cursor) extra
  exact ⟨by simp only [Access.permitted, Crypto.RISCV64.Width.bytes, position, read, beq_self_eq_true, Bool.and_self],
    by simp only [Access.permitted, Crypto.RISCV64.Width.bytes, position, write, beq_self_eq_true, Bool.and_self]⟩

theorem select_prefix {base : Crypto.RISCV64.Addr} (s : CPU) (bit : Bool) (w : Work base s)
    (pc : s.pc = base + 198#64) (cursor : s.reg 6#5 = 0#64)
    (maskValue : s.reg 5#5 = if bit then -1#64 else 0#64) (n : Nat) (bound : n ≤ 12) :
    Replay (imagesAt base) s (selectTrace s n) (selectPrefix s n) ∧
    SelectPrefixView s (selectPrefix s n) n bit := by
  induction n with
  | zero =>
    exact ⟨.nil _, ⟨rfl, cursor, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp [selectPrefix]⟩⟩
  | succ n ih =>
    let mid := selectPrefix s n
    let i : Fin 12 := ⟨n, by omega⟩
    obtain ⟨path, prev⟩ := ih (by omega)
    have start : mid.pc = base + 198#64 := by
      rw [prev.pc, if_pos (by omega : n < 12), BitVec.add_zero, pc]
    have a : selectAddress mid = s.reg 2#5 + cursorAt n := by
      rw [selectAddress, prev.frame.stack, prev.cursor]
    have b : selectOther mid = s.reg 2#5 + cursorAt n + 96#64 := by rw [selectOther, a]
    have left := add_zero_or_alt w i false
    have right := add_zero_or_alt w i true
    have readA : (Access.read (selectAddress mid) .double).permitted mid.mem = true := by
      rw [a]
      exact path.keeps_access _ (by simpa using left.1)
    have readB : (Access.read (selectOther mid) .double).permitted mid.mem = true := by
      rw [b]
      exact path.keeps_access _ (by simpa using right.1)
    have write : (Access.write (selectAddress mid) .double).permitted mid.mem = true := by
      rw [a]
      exact path.keeps_access _ (by simpa using left.2)
    have replay := fragment_replay (local_checked base).2.2.1 start (path.keeps_code w.loaded)
      (path.keeps_exec (w.executable .main)) (select_grants mid readA readB write)
    have step := select_effect mid i bit prev.cursor (prev.mask.trans maskValue)
    have value : mid.mem.read64 (if bit then selectOther mid else selectAddress mid) =
        selectedFieldWord s bit n := by
      rw [a, b, prev.memory]
      cases bit
      · simpa [selectedFieldWord] using fresh_word s false n (by omega) 0 (by decide)
      · simpa [selectedFieldWord] using fresh_word s true n (by omega) 96 (by decide)
    change Replay (imagesAt base) s (selectTrace s n ++ _) (execute select mid) ∧
      SelectPrefixView s (execute select mid) (n + 1) bit
    refine ⟨path.append replay, ⟨?_, step.cursor, step.mask.trans prev.mask,
      ⟨step.frame.stack.trans prev.frame.stack, step.frame.scalar.trans prev.frame.scalar,
        step.frame.output.trans prev.frame.output, step.frame.pool.trans prev.frame.pool⟩,
      step.counter.trans prev.index, ?_⟩⟩
    · rw [step.memory, value, a, prev.memory]
      rfl
    · rw [step.pc, prev.pc, if_pos (by omega : n < 12), BitVec.add_zero]

end Crypto.Secp256k1.PointMul.RISCV64
