import Proofs.KzgFrFromBytes.ARMPrepared

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrFromDigest (radix_squared_canonical digestAt digest_words_value referenceBytes reference_mul)
open Crypto.Kzg.FrFromDigest.ARM64 (locals inputWord)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open EthLib.Base.ByteOrder (ofLE toLE)

private theorem readable (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (width : 32 ≤ r.bytes) (read : ∀ p, r.Contains p → m.canRead p 1 = true) :
    ReadBlock m r.base := by
  have word (off : Nat) (fits : off + 8 ≤ 32) : m.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read m r valid read off 8 (Nat.le_trans fits width)
  exact ⟨by simpa using word 0 (by decide), word 8 (by decide), word 16 (by decide), word 24 (by decide)⟩

private theorem writable (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (width : 32 ≤ r.bytes) (write : ∀ p, r.Contains p → m.canWrite p 1 = true) :
    WriteBlock m r.base := by
  have word (off : Nat) (fits : off + 8 ≤ 32) : m.canWrite (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write m r valid write off 8 (Nat.le_trans fits width)
  exact ⟨by simpa using word 0 (by decide), word 8 (by decide), word 16 (by decide), word 24 (by decide)⟩

private theorem operand_pool {base : Word} {c : Invocation base} (ready : CallReady c) :
    Crypto.Kzg.FrMul.ARM64.constantAddr (called c.cpu) = (constantsRegion base).base := by
  unfold Crypto.Kzg.FrMul.ARM64.constantAddr
  rw [ready.code]
  rfl

theorem CallReady.literal {base : Word} {c : Invocation base} (ready : CallReady c) :
    readLimbs (called c.cpu).mem (locals c.cpu) = FrFromDigest.digestWords c.cpu.mem (c.cpu.readReg64 .x0) := by
  have word (i : Fin 4) :
      (called c.cpu).mem.read64 (locals c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        inputWord (FrFromDigest.digestWords c.cpu.mem (c.cpu.readReg64 .x0)) i.val := by
    rw [ready.memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  simp only [inputWord, Fin.val_zero, Fin.val_one, Nat.mul_zero, BitVec.add_zero] at a b d e
  change (called c.cpu).mem.read64 (locals c.cpu + 16#64) = _ at d
  change (called c.cpu).mem.read64 (locals c.cpu + 24#64) = _ at e
  unfold readLimbs
  rw [a, b, d, e]

theorem CallReady.operands {base : Word} {c : Invocation base} (ready : CallReady c) :
    Crypto.Kzg.FrMul.ARM64.Operands (called c.cpu) := by
  have pool := operand_pool ready
  have readRadix p (inside : (radixRegion base).Contains p) := ready.canRead (c.readRadix p inside)
  have readLocal p (inside : (stackRegion c.cpu).Contains p) := ready.canRead (c.readStack p inside)
  have readConstants p (inside : (constantsRegion base).Contains p) := ready.canRead (c.readConstants p inside)
  have writeOutput p (inside : (outputRegion c.cpu).Contains p) := ready.canWrite (c.writeOutput p inside)
  constructor
  · rw [ready.src]
    exact readable _ _ c.stackValid (by change 32 ≤ 128; decide) readLocal
  · rw [ready.data]
    exact readable _ _ c.radixValid (by change 32 ≤ 32; decide) readRadix
  · rw [pool]
    exact readable _ _ c.constantsValid (by change 32 ≤ 40; decide) readConstants
  · rw [pool, ready.readBlock _ c.constantsValid c.stackConstants (by change 32 ≤ 40; decide)]
    exact c.constantsMatch
  · rw [pool]
    exact caller_region_read _ _ c.constantsValid readConstants 32 8 (by change 40 ≤ 40; decide)
  · rw [pool, ready.readWord _ c.constantsValid c.stackConstants 32 (by change 40 ≤ 40; decide)]
    exact c.inverseMatch
  · rw [ready.dst]
    exact writable _ _ c.outputValid (by change 32 ≤ 32; decide) writeOutput
  · rw [ready.data, ready.readBlock _ c.radixValid c.stackRadix (by change 32 ≤ 32; decide), c.radixMatch]
    exact radix_squared_canonical

def multiplied (s : State) := runDecoded Crypto.Kzg.FrMul.ARM64.code (called s)

set_option maxHeartbeats 2000000 in
theorem CallReady.multiply {base : Word} {c : Invocation base} (ready : CallReady c) :
    ∃ output : Words, (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output ∧
      toLE 32 output.value = referenceBytes (digestAt c.cpu.mem (c.cpu.readReg64 .x0)) ∧
      (multiplied c.cpu).pc = base + 116#64 ∧ (multiplied c.cpu).status = .Running := by
  obtain ⟨output, memory, value, pc, status⟩ := Crypto.Kzg.FrMul.ARM64.serial_effect _ ready.operands
  refine ⟨output, ?_, ?_, pc.trans ready.link, status.1.trans ready.live⟩
  · exact memory.trans (congrArg (fun atDst => writeLimbs (called c.cpu).mem atDst output) ready.dst)
  · have decode (w : Words) : ofLE (toLE 32 w.value) = w.value := by
      rw [EthLib.Base.ByteOrder.ofLE_toLE]
      exact Nat.mod_eq_of_lt w.value_lt
    rw [Crypto.Kzg.FrMul.referenceBytes, decode, decode, ready.src, ready.data, ready.literal,
      ready.readBlock _ c.radixValid c.stackRadix (by change 32 ≤ 32; decide), c.radixMatch] at value
    rw [digest_words_value] at value
    exact value.trans (congrArg (toLE 32) (reference_mul _))


end Crypto.Kzg.FrFromBytes.ARM64
