import Proofs.Ed25519PublicKey.RISCV64PointSelect
import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedMemory

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta)

def selectLoop (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute pointSelectWord (selectLoop s n)

def pointSelectOutput (s : CPU) (bit : Bool) (i : Nat) : Addr :=
  let p := s.reg 7#5 + BitVec.ofNat 64 (8 * i)
  if bit then s.mem.read64 (p + 128#64) else s.mem.read64 p

structure PointSelectLoopView (s out : CPU) (n : Nat) (bit : Bool) : Prop where
  memory : out.mem = writeWords s.mem (s.reg 7#5) (pointSelectOutput s bit) n
  cursor : out.reg 7#5 = s.reg 7#5 + BitVec.ofNat 64 (8 * n)
  limit : out.reg 28#5 = s.reg 28#5
  mask : out.reg 6#5 = s.reg 6#5
  stack : out.reg 2#5 = s.reg 2#5
  pc : out.pc = s.pc + (if n < 16 then 0#64 else 30#64)

private theorem freshLimb (s : CPU) (bit : Bool) (n : Nat) (bound : n < 16) (shift : Nat)
    (within : shift ≤ 128) :
    (writeWords s.mem (s.reg 7#5) (pointSelectOutput s bit) n).read64
      (s.reg 7#5 + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 shift) =
    s.mem.read64 (s.reg 7#5 + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 shift) := by
  apply read64_eq_of_cells
  intro i
  apply writeWords_outside
  have index := i.isLt
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, address_delta,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem loopBound (p : Addr) (n : Nat) (bound : n + 1 ≤ 16) (valid : p.toNat + 128 < 2^64) :
    (p + BitVec.ofNat 64 (8 * n)) + 8#64 < p + 128#64 ↔ n + 1 < 16 := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add,
    ← show BitVec.ofNat 64 128 = 128#64 from rfl, BitVec.lt_def,
    BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * n + 8 < 2^64),
    Nat.mod_eq_of_lt (by decide : 128 < 2^64),
    Nat.mod_eq_of_lt (by omega : p.toNat + (8 * n + 8) < 2^64), Nat.mod_eq_of_lt valid]
  omega

set_option maxRecDepth 8192 in
theorem selectLoop_effect (s : CPU) (bit : Bool) (mask : s.reg 6#5 = if bit then -1#64 else 0#64)
    (limit : s.reg 28#5 = s.reg 7#5 + 128#64) (valid : (s.reg 7#5).toNat + 128 < 2^64)
    (n : Nat) (bound : n ≤ 16) : PointSelectLoopView s (selectLoop s n) n bit := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, rfl, rfl, rfl, ?_⟩
    all_goals simp [selectLoop]
  | succ n ih =>
    let mid := selectLoop s n
    have prior := ih (by omega)
    have next := pointSelectWord_effect mid bit (prior.mask.trans mask)
    have midMem : mid.mem = _ := prior.memory
    have midCur : mid.reg 7#5 = _ := prior.cursor
    have midLimit : mid.reg 28#5 = s.reg 7#5 + 128#64 := prior.limit.trans limit
    have midPc : mid.pc = s.pc := prior.pc.trans (by simp [show n < 16 by omega])
    have data : selectedWord mid bit = pointSelectOutput s bit n := by
      unfold selectedWord pointSelectOutput
      rw [midMem, midCur]
      have first := freshLimb s bit n (by omega) 0 (by decide)
      have second := freshLimb s bit n (by omega) 128 (by decide)
      by_cases choice : bit = true
      · simp only [choice, if_true]
        simpa only [choice] using second
      · simp only [choice, Bool.false_eq_true, if_false]
        simpa only [choice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using first
    change PointSelectLoopView s (execute pointSelectWord mid) (n + 1) bit
    refine ⟨?_, ?_, next.limit.trans prior.limit, next.mask.trans prior.mask, next.stack.trans prior.stack, ?_⟩
    · rw [next.memory, data, midCur, midMem]
      rfl
    · rw [next.cursor, midCur, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · rw [next.pc, midPc, midCur, midLimit]
      simp only [loopBound _ n bound valid]

theorem selectLoop_output (s : CPU) (bit : Bool) (mask : s.reg 6#5 = if bit then -1#64 else 0#64)
    (limit : s.reg 28#5 = s.reg 7#5 + 128#64) (valid : (s.reg 7#5).toNat + 128 < 2^64)
    (i : Fin 16) :
    (selectLoop s 16).mem.read64 (s.reg 7#5 + BitVec.ofNat 64 (8 * i.val)) =
      pointSelectOutput s bit i.val := by
  rw [(selectLoop_effect s bit mask limit valid 16 (by decide)).memory]
  exact writeWords_word _ _ _ 16 i.val i.isLt (by decide)

end Crypto.Ed25519.PublicKey.RISCV64
