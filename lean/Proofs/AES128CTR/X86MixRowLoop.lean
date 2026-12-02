import Proofs.AES128CTR.X86MixRow
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (bv_add_sub_add_left)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (read64_write64)

def mixRowCycle (s : Cpu) : Cpu := execute (mixLatch (-0xcf#64) 6) (runMixRow s)

theorem mix_row_cycle_effect (s : Cpu) (base : Val) (i : Fin 8) (live : s.ms = none)
    (pc : s.rip = mixPC base 6) (count : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (rows : ShiftRowsLiterals base s.mem) (rotations : RotationLiterals base s.mem)
    (skip : canonical (mixPC base 0xc6) = true) (loop : canonical (mixPC base 6) = true) :
    let out := mixRowCycle s
    out.mem = mixRowMemory s ∧ out.ms = none ∧
    out.regs.get .rcx = BitVec.ofNat 64 (i.val + 1) ∧
    (∀ r, keepRowRegister r → r ≠ .rcx → out.regs.get r = s.regs.get r) ∧
    out.rip = mixPC base (if i.val + 1 < 8 then 6 else 0xd5) := by
  let row := runMixRow s
  obtain ⟨mem, regs, running, next⟩ := mix_row_effect s base live pc rows rotations skip
  have canonicalTarget : canonical (row.rip + (5#64 + BitVec.ofNat 64 6 + (-0xcf#64))) = true := by
    rw [next, mixPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact loop
  obtain ⟨index, memory, wake, cursor⟩ := mix_latch_effect row i (-0xcf#64) 6 running
    ((regs .rcx (by decide)).trans count) canonicalTarget
  unfold mixRowCycle
  refine ⟨memory.trans mem, wake, ?_, ?_, ?_⟩
  · change (execute (mixLatch (-0xcf#64) 6) row).regs.get .rcx = _
    rw [index]
    exact Regs.get_set_same _ _ _
  · intro r keep other
    change (execute (mixLatch (-0xcf#64) 6) row).regs.get r = _
    rw [index, Regs.get_set_ne _ _ _ _ other.symm]
    exact regs r keep
  · change (execute (mixLatch (-0xcf#64) 6) row).rip = _
    rw [cursor, next]
    by_cases more : i.val + 1 < 8
    · rw [if_pos more, if_pos more, mixPC, BitVec.add_assoc]
      rfl
    · rw [if_neg more, if_neg more]
      exact mix_pc_add base 0xca 11

theorem indexed_lane_address (s : Cpu) (r : GPR) (i : Fin 8)
    (index : s.regs.get .rcx = BitVec.ofNat 64 i.val) :
    mixIndexedAddress s r = laneAddress (s.regs.get r) i := by
  rw [mixIndexedAddress, index, laneAddress, ← BitVec.ofNat_mul, Nat.mul_comm i.val]

theorem read_word_outside_store (m : Mem) (read written value : Val)
    (separate : ∀ j : Fin 8, 8 ≤ (read + BitVec.ofNat 64 j.val - written).toNat) :
    (m.writeSize .q written value).readSize .q read = m.readSize .q read := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  exact store64_outside m written value _ (separate ⟨j, hj⟩)

theorem read_other_plane (m : Mem) (buffer : Val) (i j : Fin 8) (value : Val) (different : i ≠ j) :
    (m.writeSize .q (laneAddress buffer j) value).readSize .q (laneAddress buffer i) =
      m.readSize .q (laneAddress buffer i) := by
  apply read_word_outside_store
  intro k
  rw [laneAddress, laneAddress, BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left]
  have disjoint : ∀ (a b c : Fin 8), a ≠ b →
      8 ≤ (BitVec.ofNat 64 (8 * a.val + c.val) - BitVec.ofNat 64 (8 * b.val)).toNat := by decide +kernel
  exact disjoint i j k different

end Crypto.AES128CTR.X86_64
