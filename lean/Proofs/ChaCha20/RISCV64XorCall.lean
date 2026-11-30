import Proofs.ChaCha20.RISCV64XorChunk

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Instruction)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (setPC)

def streamKey (s : CPU) : Addr := s.reg 9#5
def streamNonce (s : CPU) : Addr := s.reg 18#5

def callArguments (s : CPU) : CPU :=
  let a := (s.put 10#5 (streamKey s)).put 11#5 (s.reg 19#5)
  let b := (a.put 12#5 (streamNonce s)).put 13#5 (s.reg 2#5)
  setPC (b.put 1#5 (s.pc + 12#64)) (s.pc - 1004#64)

def enterBlock (s : CPU) : CPU := execute (blockArguments ++ [localBlockCall]) s

theorem call_effect (s : CPU) : enterBlock s = callArguments s := by
  simp (config := { decide := true }) [enterBlock, callArguments, blockArguments, localBlockCall,
    execute, xorMove, xorScalar, Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance,
    streamKey, streamNonce, setPC, Vector.getElem_set, BitVec.add_assoc, BitVec.sub_eq_add_neg]

structure NestedEntry (s : CPU) : Prop where
  aligned : s.pc.toNat % 2 = 0
  keyScratch : ∀ i < 32, 64 ≤ (atByte (streamKey s) i - s.reg 2#5).toNat
  nonceScratch : ∀ i < 12, 64 ≤ (atByte (streamNonce s) i - s.reg 2#5).toNat
  keyFrame : ∀ i < 32, 96 ≤ (atByte (streamKey s) i - frameBase s).toNat
  nonceFrame : ∀ i < 12, 96 ≤ (atByte (streamNonce s) i - frameBase s).toNat

def nestedBlock (s : CPU) : CPU := runBlock (enterBlock s)

structure NestedResult (s t : CPU) : Prop where
  output : readBytes t.mem (s.reg 2#5) 64 =
    Crypto.Reference.chacha20Block (readBytes s.mem (streamKey s) 32) (streamCounter s)
      (readBytes s.mem (streamNonce s) 12)
  pc : t.pc = s.pc + 12#64
  stack : t.reg 2#5 = s.reg 2#5
  saves : ∀ i < 12, t.reg (stackWord i) = s.reg (stackWord i)
  exterior : ∀ a, 96 ≤ (a - frameBase s).toNat → 64 ≤ (a - s.reg 2#5).toNat →
    t.mem.cells a = s.mem.cells a

attribute [local irreducible] runBlock enterBlock

set_option maxHeartbeats 4100000 in
theorem nested_effect (s : CPU) (entry : NestedEntry s) : NestedResult s (nestedBlock s) := by
  have effect := call_effect s
  let args := enterBlock s
  change args = _ at effect
  have keep (r : Reg) (a : r ≠ 10#5) (b : r ≠ 11#5) (c : r ≠ 12#5) (d : r ≠ 13#5)
      (link : r ≠ 1#5) : args.reg r = s.reg r := by
    rw [effect]
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [callArguments, a, b, c, d, link, zero]
  have mem : args.mem = s.mem := by rw [effect]; rfl
  have g : key args = streamKey s ∧ nonce args = streamNonce s ∧
      UInt32.ofBitVec (counter args) = streamCounter s ∧ destination args = s.reg 2#5 ∧
      args.reg 1#5 = s.pc + 12#64 := by
    rw [effect]
    simp (config := { decide := true }) [key, nonce, counter, destination, callArguments,
      keyReg, counterReg, nonceReg, outputReg, streamCounter, streamKey, streamNonce,
      setPC, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  obtain ⟨k, n, c, out, link⟩ := g
  have sp : args.reg 2#5 = s.reg 2#5 := keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have frame : frameBase args = frameBase s := congrArg (· - 96#64) sp
  have ret : (args.reg 1#5).toNat % 2 = 0 := by
    rw [link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    change (s.pc.toNat + 12) % 2 = 0
    have even := entry.aligned
    omega
  have frameScratch : ∀ i < 96, 64 ≤ (frameBase s + BitVec.ofNat 64 i - s.reg 2#5).toNat := by
    intro i fit
    have diff : frameBase s + BitVec.ofNat 64 i - s.reg 2#5 = -96#64 + BitVec.ofNat 64 i := by
      rw [frameBase, BitVec.sub_eq_add_neg (s.reg 2#5) 96#64, BitVec.add_assoc,
        BitVec.add_comm (s.reg 2#5), BitVec.add_sub_cancel]
    rw [diff, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    change 64 ≤ (2 ^ 64 - 96 + i) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have admissible : BlockEntry args := by
    refine ⟨ret, ?_, ?_, ?_, ?_⟩
    · change (∀ i < 32, 64 ≤ (atByte (key args) i - destination args).toNat) ∧
        (∀ i < 12, 64 ≤ (atByte (nonce args) i - destination args).toNat)
      rw [k, n, out]
      exact ⟨entry.keyScratch, entry.nonceScratch⟩
    · simpa only [k, frame, atByte] using entry.keyFrame
    · simpa only [n, frame, atByte] using entry.nonceFrame
    · simpa only [frame, out] using frameScratch
  have result := block_serial args admissible
  change NestedResult s (runBlock args)
  refine ⟨?_, result.returns.trans link, result.stack.trans sp, ?_, ?_⟩
  · simpa only [out, mem, k, n, c] using result.output
  · intro i hi
    have other : ∀ j : Fin 12, stackWord j.val ≠ 10#5 ∧ stackWord j.val ≠ 11#5 ∧
        stackWord j.val ≠ 12#5 ∧ stackWord j.val ≠ 13#5 ∧ stackWord j.val ≠ 1#5 := by decide +kernel
    obtain ⟨a, b, c, d, e⟩ := other ⟨i, hi⟩
    exact (result.saved i hi).trans (keep _ a b c d e)
  · intro addr outside scratch
    simpa only [out, frame, mem] using result.exterior addr (by rwa [frame]) (by rwa [out])

end Crypto.ChaCha20.RISCV64
