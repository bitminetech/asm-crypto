import Proofs.SHA512OneShot.RISCV64FinalizeControl
import Proofs.SHA512OneShot.RISCV64ZeroPad

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (address_delta read8_write8 cells_write8_outside read8_of_cell)
open Crypto.Reference.SHA512Digest (tailCount)

def padBlock (s : CPU) (n : Nat) :=
  seedPadGuard.step (runSeedZeroPad (execute seedFinalPrefix s) (127 - n))

structure PaddedBlock (s out : CPU) (n : Nat) : Prop where
  cursor : out.pc = s.pc + 50#64
  context : out.reg 8#5 = s.reg 10#5
  output : out.reg 9#5 = s.reg 11#5
  buffer : out.reg 18#5 = seedBuffer s
  stack : out.reg 2#5 = s.reg 2#5
  message : ∀ j < n, out.mem.read8 (seedBuffer s + BitVec.ofNat 64 j) =
    s.mem.read8 (seedBuffer s + BitVec.ofNat 64 j)
  marker : out.mem.read8 (seedBuffer s + BitVec.ofNat 64 n) = 128#8
  zeroes : ∀ j, n < j → j < 128 → out.mem.read8 (seedBuffer s + BitVec.ofNat 64 j) = 0#8
  outside : ∀ p : Addr, 128 ≤ (p - seedBuffer s).toNat → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
theorem padBlock_effect (s : CPU) (count : BitVec 64) (value : s.mem.read64 (s.reg 10#5 + 64#64) = count) :
    PaddedBlock s (padBlock s (count.toNat % 128)) (count.toNat % 128) := by
  let n := count.toNat % 128
  let marked := execute seedFinalPrefix s
  let zeroed := runSeedZeroPad marked (127 - n)
  have fits : n < 128 := Nat.mod_lt _ (by decide)
  have cursor : n + 1 + (127 - n) = 128 := by omega
  have mark := paddingPrefix_effect s count value
  have length : count &&& 127#64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have initial : marked.reg 5#5 = BitVec.ofNat 64 (n + 1) := by
    rw [show marked.reg 5#5 = _ from mark.index, length, BitVec.ofNat_add]
  have clear := runZeroPad_result marked (n + 1) 128 (127 - n) initial mark.limit (by rw [cursor]) (by decide)
  have atEnd : zeroed.reg 5#5 = 128#64 := by
    rw [show zeroed.reg 5#5 = _ from clear.index, cursor]
  have done : padBlock s n = zeroed.advance 16 := seedPadGuard_done zeroed atEnd (clear.limit.trans mark.limit)
  have memory : marked.mem = s.mem.write8 (seedBuffer s + BitVec.ofNat 64 n) 128#8 := by
    rw [show marked.mem = _ from mark.memory, length]
  have same (j : Nat) (part : j ≤ n) :
      (padBlock s n).mem.read8 (seedBuffer s + BitVec.ofNat 64 j) =
        marked.mem.read8 (seedBuffer s + BitVec.ofNat 64 j) := by
    rw [done]
    apply read8_of_cell
    apply clear.outside
    rw [show marked.reg 18#5 = _ from mark.buffer, address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64)]
    exact Or.inl (by omega)
  change PaddedBlock s (padBlock s n) n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [done, Crypto.RISCV64.pc_advance, show zeroed.pc = _ from clear.pc,
      show marked.pc = _ from mark.cursor, BitVec.add_assoc]
    rfl
  · rw [done, Crypto.RISCV64.reg_advance]
    exact clear.context.trans mark.context
  · rw [done, Crypto.RISCV64.reg_advance]
    exact clear.output.trans mark.output
  · rw [done, Crypto.RISCV64.reg_advance]
    exact clear.buffer.trans mark.buffer
  · rw [done, Crypto.RISCV64.reg_advance]
    exact clear.stack.trans mark.stack
  · intro j inside
    rw [same j (by omega), memory, read8_write8, if_neg]
    intro eq
    have fixed := congrArg (fun a : Addr => (a - seedBuffer s).toNat) eq
    dsimp only at fixed
    rw [address_delta, address_delta, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : n < 2^64)] at fixed
    omega
  · rw [same n (by omega), memory, read8_write8, if_pos rfl]
  · intro j low high
    rw [done]
    change zeroed.mem.read8 _ = 0#8
    rw [← show marked.reg 18#5 = _ from mark.buffer]
    exact clear.zeroed j (by omega) (by omega)
  · intro p apart
    have kept := clear.outside p (by rw [show marked.reg 18#5 = _ from mark.buffer, cursor]; exact Or.inr apart)
    have away : p ≠ seedBuffer s + BitVec.ofNat 64 n := by
      intro located
      rw [located, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)] at apart
      omega
    rw [done]
    change zeroed.mem.cells p = _
    rw [kept, memory]
    exact cells_write8_outside _ _ _ _ away

end Crypto.SHA512OneShot.RISCV64
