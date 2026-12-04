import Proofs.AES128GHASH.RISCV64.ReferenceFrame

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Addr Reg)

def bodyReference (s : CPU) : Block :=
  ethUpdate (limbsState s).input.pack (Limbs.mk (s.reg 16#5) (s.reg 17#5)).pack
    (message s.mem (s.reg 12#5) (count s).toNat)

def runBody (s : CPU) : CPU :=
  let size := (count s).toNat
  let complete := runFullBlocks s (size / 16)
  if size % 16 = 0 then complete else runTailCycle complete (size % 16)

structure BodyResult (s out : CPU) : Prop where
  hash : (limbsState out).input.pack = bodyReference s
  pc : out.pc = s.pc
  count : AES128GHASH.RV64.count out = 0#64
  regs : ∀ r : Reg, r ∈ headerRegs → out.reg r = s.reg r
  memory : ∀ p : Addr, 16 ≤ (p - s.reg 2#5).toNat → out.mem.cells p = s.mem.cells p

private theorem header_in_tail (r : Reg) (held : r ∈ headerRegs) : r ∈ tailRegs := by
  have subset : headerRegs.all (fun r => decide (r ∈ tailRegs)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp subset r held)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem run_body_effect (s : CPU) (reduction : hasReduction s)
    (apart : ∀ i < (count s).toNat, 16 ≤
      (s.reg 12#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    BodyResult s (runBody s) := by
  let size := (count s).toNat
  let n := size / 16
  let rem := size % 16
  let complete := runFullBlocks s n
  have balance : size = 16 * n + rem := by dsimp [n, rem]; omega
  have fits : 16 * n ≤ (count s).toNat := by change 16 * n ≤ size; omega
  have remSmall : rem < 16 := Nat.mod_lt _ (by decide)
  have progress : FullProgress s complete n := full_blocks_progress s n fits reduction
  have leftover : (count complete).toNat = rem := by
    have left := progress.leftover
    change (count complete).toNat = size - 16 * n at left
    omega
  let h := (Limbs.mk (s.reg 16#5) (s.reg 17#5)).pack
  let accumulated := fullBlocksValue s.mem (s.reg 12#5) (limbsState s).input.pack h n
  have ref : bodyReference s =
      if rem = 0 then accumulated
      else mul (accumulated ^^^ ethPaddedBlock (message s.mem (s.reg 12#5) size) (16 * n)) h :=
    update_reference_split s.mem (s.reg 12#5) size (limbsState s).input.pack h
  have progressed : (limbsState complete).input.pack = accumulated := progress.hash
  by_cases empty : rem = 0
  · have path : runBody s = complete := by
      unfold runBody
      change (if rem = 0 then complete else _) = _
      rw [if_pos empty]
    rw [path]
    refine ⟨?_, progress.pc, BitVec.eq_of_toNat_eq (leftover.trans empty), progress.header, ?_⟩
    · rw [ref, if_pos empty, progressed]
    · intro p _
      rw [progress.memory]
  · have lengthReg : count complete = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq
      rw [leftover, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
    have clear (i : Nat) (bound : i < rem) :
        16 ≤ (complete.reg 12#5 + BitVec.ofNat 64 i - complete.reg 2#5).toNat := by
      rw [progress.cursor, progress.header 2#5 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
      apply apart
      change 16 * n + i < size
      omega
    have suffix := tail_cycle_effect complete rem lengthReg (by omega) remSmall progress.constant clear
    have exactTail : (paddedBlock complete rem).pack =
        ethPaddedBlock (message s.mem (s.reg 12#5) size) (16 * n) := by
      apply tail_reference s.mem (s.reg 12#5) size n rem balance complete
      intro i _
      rw [progress.memory, progress.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
    have path : runBody s = runTailCycle complete rem := by
      unfold runBody
      change (if rem = 0 then complete else _) = _
      rw [if_neg empty]
    rw [path]
    refine ⟨?_, suffix.2.1.trans progress.pc, suffix.2.2.1, ?_, ?_⟩
    · rw [suffix.1, ref, if_neg empty, exactTail, progressed,
        progress.header 16#5 (by decide), progress.header 17#5 (by decide)]
    · intro r held
      exact (suffix.2.2.2.2 r held).trans (progress.header r held)
    · intro p outside
      apply Eq.trans (suffix.2.2.2.1 p (by rw [progress.header 2#5 (by decide)]; exact outside))
      rw [progress.memory]

#print axioms run_body_effect
end AES128GHASH.RV64
