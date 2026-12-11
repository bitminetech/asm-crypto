import Proofs.KzgFrCanonical.ARMPrepared

namespace Crypto.Kzg.FrCanonical.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toLE)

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

theorem CallReady.operands {base : Word} {c : Invocation base} (ready : CallReady c) :
    Crypto.Kzg.FrMul.ARM64.Operands (called c.cpu) := by
  have pool := operand_pool ready
  have readInput p (inside : (inputRegion c.cpu).Contains p) := ready.canRead (c.readInput p inside)
  have readLocal p (inside : (stackRegion c.cpu).Contains p) := ready.canRead (c.readStack p inside)
  have readConstants p (inside : (constantsRegion base).Contains p) := ready.canRead (c.readConstants p inside)
  have writeOutput p (inside : (outputRegion c.cpu).Contains p) := ready.canWrite (c.writeOutput p inside)
  constructor
  · rw [ready.src]
    exact readable _ _ c.inputValid (by change 32 ≤ 32; decide) readInput
  · rw [ready.data]
    exact readable _ _ c.stackValid (by change 32 ≤ 128; decide) readLocal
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
  · rw [ready.data, ready.literal]
    decide +kernel

def multiplied (s : State) := runDecoded Crypto.Kzg.FrMul.ARM64.code (called s)

theorem CallReady.multiply {base : Word} {c : Invocation base} (ready : CallReady c) :
    ∃ output : Words, (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output ∧
      toLE 32 output.value = referenceBytes (toLE 32 (readLimbs c.cpu.mem (inputRegion c.cpu).base).value) ∧
      (multiplied c.cpu).pc = base + 56#64 ∧ (multiplied c.cpu).status = .Running ∧
      (multiplied c.cpu).readReg64 .x0 = 0 := by
  obtain ⟨output, memory, value, pc, status, ok⟩ := Crypto.Kzg.FrMul.ARM64.serial_effect _ ready.operands
  refine ⟨output, ?_, ?_, pc.trans ready.link, status.trans ready.live, ok⟩
  · exact memory.trans (congrArg (fun atDst => writeLimbs (called c.cpu).mem atDst output) ready.dst)
  · rw [ready.src, ready.data, ready.literal, ready.readBlock _ c.inputValid c.stackInput (by change 32 ≤ 32; decide)] at value
    exact value.trans (multiply_one _)

end Crypto.Kzg.FrCanonical.ARM64
