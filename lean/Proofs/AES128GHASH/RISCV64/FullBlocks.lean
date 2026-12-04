import Proofs.AES128GHASH.RISCV64.FullLoop

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Addr Memory Reg)
open EthLib.Base.ByteOrder (ofBE)

def runFullBlocks (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => runFullCycle (runFullBlocks s n)

def fullWords (m : Memory) (p : Addr) : Limbs :=
  ⟨BitVec.ofNat 64 (ofBE (octets m p 8)),
    BitVec.ofNat 64 (ofBE (octets m (p + 8#64) 8))⟩

def fullBlocksValue (m : Memory) (p : Addr) (y h : Block) : Nat → Block
  | 0 => y
  | n + 1 => mul (fullBlocksValue m p y h n ^^^ (fullWords m (p + BitVec.ofNat 64 (16 * n))).pack) h

structure FullProgress (s out : CPU) (n : Nat) : Prop where
  hash : (limbsState out).input.pack =
    fullBlocksValue s.mem (s.reg 12#5) (limbsState s).input.pack (Limbs.mk (s.reg 16#5) (s.reg 17#5)).pack n
  constant : hasReduction out
  header : ∀ r : Reg, r ∈ headerRegs → out.reg r = s.reg r
  memory : out.mem = s.mem
  pc : out.pc = s.pc
  cursor : out.reg 12#5 = s.reg 12#5 + BitVec.ofNat 64 (16 * n)
  leftover : (count out).toNat = (count s).toNat - 16 * n

attribute [local irreducible] runFullCycle

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem full_blocks_progress (s : CPU) (n : Nat) (enough : 16 * n ≤ (count s).toNat)
    (reduction : hasReduction s) : FullProgress s (runFullBlocks s n) n := by
  induction n with
  | zero =>
    exact ⟨rfl, reduction, fun _ _ => rfl, rfl, rfl,
      by simp [runFullBlocks], by simp [runFullBlocks]⟩
  | succ n ih =>
    let before := runFullBlocks s n
    have prior : FullProgress s before n := ih (by omega)
    have hasBlock : 16 ≤ (count before).toNat := by rw [prior.leftover]; omega
    obtain ⟨value, mem, pc, constant, cursor, remaining, header⟩ := full_cycle_effect before hasBlock prior.constant
    change FullProgress s (runFullCycle before) (n + 1)
    refine ⟨?_, constant, fun r hr => (header r hr).trans (prior.header r hr),
      mem.trans prior.memory, pc.trans prior.pc, ?_, ?_⟩
    · have input : packedInput before = fullWords s.mem (s.reg 12#5 + BitVec.ofNat 64 (16 * n)) := by
        change fullWords before.mem (before.reg 12#5) = _
        rw [prior.memory, prior.cursor]
      rw [show (limbsState (runFullCycle before)).input.pack = _ from value, prior.hash, input,
        prior.header 16#5 (by decide), prior.header 17#5 (by decide)]
      rfl
    · rw [show (runFullCycle before).reg 12#5 = _ from cursor, prior.cursor, BitVec.add_assoc,
        ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add]
      congr 2
    · rw [show count (runFullCycle before) = _ from remaining, BitVec.toNat_sub_of_le, prior.leftover]
      · simp only [BitVec.toNat_ofNat]
        omega
      · rw [BitVec.le_def]
        exact hasBlock

#print axioms full_blocks_progress
end AES128GHASH.RV64
