import Proofs.Ed25519PointMul.RISCV64Select
import Proofs.Ed25519PointMul.RISCV64MaskReplay
import Proofs.Ed25519FePow.RISCV64FreshFragments

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PointEncode.ARM64 (slice)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePoly_eq observePolyCode_length forwardEven)
open Crypto.HMACSHA256.ARM64 (writeWords_byte read64_byte)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem selectData (s : CPU) : dataEvents selectCode s =
    [Access.read (s.reg 7#5) .double, Access.read (s.reg 7#5 + 128#64) .double,
      Access.write (s.reg 7#5) .double] := by
  simp (config := {decide := true}) [selectCode, dataEvents, execute, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg]

def selectEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => selectEvents s n ++ observePolyCode selectCode (selectLoop s n)

theorem selectEvents_length (s : CPU) (n : Nat) : (selectEvents s n).length = 8 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [selectEvents, List.length_append, ih, observePolyCode_length, Nat.mul_succ]; rfl

theorem Call.slotNoWrap {base : Addr} (c : Call base) :
    (frameRegion c.cpu).base.toNat + 128 < 2^64 := by
  have area := c.stack.ram.offset (k := 752) (size := 496) (by decide) (by decide)
  have good := area.noWrap
  change (frameRegion c.cpu).base.toNat + 496 ≤ 2^64 at good
  omega

theorem selectReplay {base : Addr} (c : Call base) {s : CPU} {prior : List (List Access)}
    (path : Trace base c.cpu c.start prior s) (pc : s.pc = base + 218#64)
    (cursor : s.reg 7#5 = (frameRegion c.cpu).base)
    (limit : s.reg 13#5 = s.reg 7#5 + 128#64)
    (bit : Bool) (mask : s.reg 5#5 = if bit then -1#64 else 0#64)
    (n : Nat) (bound : n ≤ 16) :
    Trace base c.cpu s (selectEvents s n) (selectLoop s n) := by
  have noWrap : (s.reg 7#5).toNat + 128 < 2^64 := cursor.symm ▸ c.slotNoWrap
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have front := ih (by omega)
    let m := selectLoop s n
    have scope := path.append front
    have state := selectLoop_effect s bit mask limit noWrap n (by omega)
    have atPC : m.pc = base + 218#64 := by
      rw [show m.pc = _ from state.pc, if_pos (by omega), BitVec.add_zero, pc]
    have here : m.reg 7#5 = (stackRegion c.cpu).base + BitVec.ofNat 64 (752 + 8*n) := by
      rw [show m.reg 7#5 = _ from state.cursor, cursor]
      unfold frameRegion slice
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have there : m.reg 7#5 + 128#64 = (stackRegion c.cpu).base + BitVec.ofNat 64 (880 + 8*n) := by
      rw [here, BitVec.add_assoc, ← show BitVec.ofNat 64 128 = 128#64 from rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    have grant (a : Access) (h : a ∈ dataEvents selectCode m) :
        a.permitted m.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
      rw [selectData] at h
      have area := c.currentStack scope
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · rw [here]; exact area.readWord (752 + 8*n) (by omega) (by omega)
      · rw [there]; exact area.readWord (880 + 8*n) (by omega) (by omega)
      · rw [here]; exact area.writeWord (752 + 8*n) (by omega) (by omega)
    have evenBase : base.toNat % 2 = 0 := by have := c.aligned; omega
    have last := segment (scope := borrow base c.cpu) (start := 85) (count := 8) selectCode
      (c.wrapper.native scope) atPC (atPC.symm ▸ forwardEven _ _ evenBase (by decide))
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (c.permissions.preserved scope.permissions) grant
    exact front.append last

theorem selectLoop_keeps (s : CPU) (r : Reg) (a : r ≠ 7#5) (b : r ≠ 29#5) (c : r ≠ 30#5) (n : Nat) :
    (selectLoop s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih => exact (pointSelectWord_keeps _ r a b c).trans ih

private theorem byteAddress (p : Addr) (j : Nat) :
    p + BitVec.ofNat 64 (8 * (j / 8)) + BitVec.ofNat 64 (j % 8) = p + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]

theorem selectBytes (s : CPU) (bit : Bool) (mask : s.reg 5#5 = if bit then -1#64 else 0#64)
    (limit : s.reg 13#5 = s.reg 7#5 + 128#64) (valid : (s.reg 7#5).toNat + 128 < 2^64) :
    pointAt (selectLoop s 16) (s.reg 7#5) =
      if bit then pointAt s (s.reg 7#5 + 128#64) else pointAt s (s.reg 7#5) := by
  have memory := (selectLoop_effect s bit mask limit valid 16 (by decide)).memory
  split
  all_goals
    rename_i chosen
    apply Vector.ext
    intro j hj
    let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
    have word := writeWords_byte s.mem (s.reg 7#5) (pointSelectOutput s bit) 16 (j / 8) k (by omega) (by decide)
    rw [show k.val = j % 8 from rfl, byteAddress] at word
    simp only [pointAt, Vector.getElem_ofFn, memory, word]
    unfold pointSelectOutput
    simp only [chosen, if_true, if_false, Bool.false_eq_true]
    first
    | rw [show s.reg 7#5 + BitVec.ofNat 64 (8 * (j / 8)) + 128#64 =
          s.reg 7#5 + 128#64 + BitVec.ofNat 64 (8 * (j / 8)) by ac_rfl]
      have byte := read64_byte s.mem (s.reg 7#5 + 128#64 + BitVec.ofNat 64 (8 * (j / 8))) k
      rw [show k.val = j % 8 from rfl, byteAddress] at byte
      rw [byte]
    | have byte := read64_byte s.mem (s.reg 7#5 + BitVec.ofNat 64 (8 * (j / 8))) k
      rw [show k.val = j % 8 from rfl, byteAddress] at byte
      rw [byte]

end Crypto.Ed25519.PointMul.RISCV64
