import Proofs.BlsG1Neg.ARM64ActualCall
import Proofs.BlsG1Neg.WordOutput

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline
open Crypto.BlsG1Neg (copyRegion separate_words)
open Crypto.BlsG1Neg.ARM64 (copied_words)
open Crypto.BlsFpNeg.ARM64.Standard.Actual (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)

structure InputApart (s : Arm64.State) : Prop where
  savedValid : (copyRegion (s.sp - 96#64) 12).Valid
  fromSaved : (copyRegion (s.readReg64 .x0 + 48#64) 6).Disjoint (copyRegion (s.sp - 96#64) 12)
  fromX : (copyRegion (s.readReg64 .x0 + 48#64) 6).Disjoint (copyRegion (s.readReg64 .x1) 6)
  fromZ : (copyRegion (s.readReg64 .x0 + 48#64) 6).Disjoint (copyRegion (s.readReg64 .x1 + 96#64) 6)

set_option maxRecDepth 8192 in
theorem input_staged (s : Arm64.State) (g : PrefixGrants s) (apart : InputApart s) :
    readWords (staged s).mem (s.sp - 144#64) = readWords s.mem (s.readReg64 .x0 + 48#64) := by
  have p := prefix_effect s g
  have cap := capture_effect s g.aligned g.frameAligned g.frameWrite
  have inputValid : (copyRegion (s.readReg64 .x0 + 48#64) 6).Valid := by simpa [copyRegion] using g.inputY
  have outputX : (copyRegion (s.readReg64 .x1) 6).Valid := by simpa [copyRegion] using g.outputX
  have outputZ : (copyRegion (s.readReg64 .x1 + 96#64) 6).Valid := by simpa [copyRegion] using g.outputZ
  rw [p.stageMemory]
  change Crypto.BlsFpNeg.ARM64.readWords _ _ = Crypto.BlsFpNeg.ARM64.readWords _ _
  rw [copied_words, p.secondMemory]
  rw [separate_words _ inputValid outputZ apart.fromZ, p.firstMemory]
  rw [separate_words _ inputValid outputX apart.fromX, cap.memory, frameMem]
  exact separate_words (fun i => s.readReg64 (savedRegister i)) inputValid apart.savedValid apart.fromSaved

#print axioms input_staged
end Crypto.BlsG1Neg.ARM64Actual
