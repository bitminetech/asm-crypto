import Proofs.BlsPsi.ARMLinked
import Proofs.BlsPsi.ARMInvocation

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFpNeg (negateWords modulusWords modulus Result)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpNeg.ARM64.Standard (entryMoves prefix_effect arm64ModulusOffset)

namespace Neg
export Crypto.BlsFpNeg.ARM64.Standard.Actual (Operands fullCode image entry_serial native_trace frame public_trace)
abbrev publicArgs := Crypto.BlsFpNeg.ARM64.StandardTrace.publicArgsFor 16
end Neg

structure NegEntry (base : Address) (s : State) : Prop where
  pc : s.pc = negateAt base
  live : s.status = .Running
  loaded : (imageAt base .negate).CodeLoaded s.mem
  inputValid : (readWords s.mem (s.readReg64 .x0)).value < modulus
  parameters : Neg.Operands (runDecoded entryMoves s)

def negated (s : State) : State := runDecoded Neg.fullCode s

structure NegEffect (s t : State) : Prop where
  memory : t.mem = writeWords s.mem (s.readReg64 .x1) (negateWords (readWords s.mem (s.readReg64 .x0)))
  ret : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  value : Result (readWords s.mem (s.readReg64 .x0)).bytes
    (negateWords (readWords s.mem (s.readReg64 .x0))).bytes
  abi : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s t

theorem neg_effect {base : Address} {s : State} (ready : NegEntry base s) : NegEffect s (negated s) := by
  obtain ⟨memory, ret, stack, live, _, _⟩ := Neg.entry_serial s ready.parameters ready.inputValid
  exact ⟨memory, ret, stack, live.trans ready.live,
    Crypto.BlsFpNeg.negateWords_reference _ ready.inputValid, Neg.frame s⟩

theorem neg_paired {base : Address} {s t : State} (left : NegEntry base s) (right : NegEntry base t)
    (same : PublicRegisters (Neg.publicArgs false) s t) :
    ∃ events, events.length = 34 ∧
      LinkedExecution (imageAt base) s events (negated s) ∧
      LinkedExecution (imageAt base) t events (negated t) := by
  obtain ⟨e,leftRun⟩ := Neg.native_trace left.pc left.live left.loaded left.parameters left.inputValid
  obtain ⟨f,rightRun⟩ := Neg.native_trace right.pc right.live right.loaded right.parameters right.inputValid
  rw [← Neg.public_trace leftRun rightRun same] at rightRun
  exact ⟨e,leftRun.event_count.trans (by decide +kernel),embed_negation leftRun,embed_negation rightRun⟩

theorem neg_operands {base : Address} {s : State} (pc : s.pc = negateAt base)
    (input : (Crypto.BlsFpNeg.ARM64.fieldRegion (s.readReg64 .x0)).Valid)
    (output : (Crypto.BlsFpNeg.ARM64.fieldRegion (s.readReg64 .x1)).Valid)
    (constant : (Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).Valid)
    (loadInput : ∀ p, (Crypto.BlsFpNeg.ARM64.fieldRegion (s.readReg64 .x0)).Contains p → s.mem.canRead p 1 = true)
    (storeOutput : ∀ p, (Crypto.BlsFpNeg.ARM64.fieldRegion (s.readReg64 .x1)).Contains p → s.mem.canWrite p 1 = true)
    (loadConstant : ∀ p, (Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).Contains p → s.mem.canRead p 1 = true)
    (modulusValue : readWords s.mem (Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).base = modulusWords) :
    Neg.Operands (runDecoded entryMoves s) := by
  obtain ⟨outputReg, inputReg, _, mem, _, _, prefixPC⟩ := prefix_effect s
  have address : Crypto.BlsFpNeg.ARM64.Standard.Actual.constantAddr (runDecoded entryMoves s) =
      (Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).base := by
    simp [Crypto.BlsFpNeg.ARM64.Standard.Actual.constantAddr, arm64ModulusOffset, prefixPC, pc,
      Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion, Crypto.BlsFpNeg.StandardImage.arm64ModulusOffset,
      BitVec.add_assoc]
  have fits (i : Fin 6) : i.val * 8 + 8 ≤ 48 := by have := i.isLt; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [mem, inputReg] using
      (fun i => caller_region_read _ _ input loadInput _ _ (fits i))
  · rw [mem, address]
    exact fun i => caller_region_read _ _ constant loadConstant _ _ (fits i)
  · simpa only [mem, address] using modulusValue
  · simpa only [mem, outputReg] using
      (fun i => caller_region_write _ _ output storeOutput _ _ (fits i))

end Crypto.BlsPsi.ARM64
