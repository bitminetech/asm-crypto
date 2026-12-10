import Proofs.BlsG1Neg.ARM64ActualEntry

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords frameMem)
open Crypto.BlsG1Neg.ARM64 (Word copyRegion WordGrants copy_coordinate)

def firstCopy (s : Arm64.State) := runDecoded (Crypto.BlsG1Neg.ARM64.copyCoordinate 0) (captured s)
def secondCopy (s : Arm64.State) := runDecoded (Crypto.BlsG1Neg.ARM64.copyCoordinate 96) (firstCopy s)
def staged (s : Arm64.State) := runDecoded stage (secondCopy s)
def prepared (s : Arm64.State) := runDecoded beforeCall s

structure PrefixGrants (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  frameWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  inputX : (copyRegion (s.readReg64 .x0) 3).Valid
  outputX : (copyRegion (s.readReg64 .x1) 3).Valid
  inputZ : (copyRegion (s.readReg64 .x0 + 96#64) 3).Valid
  outputZ : (copyRegion (s.readReg64 .x1 + 96#64) 3).Valid
  inputY : (copyRegion (s.readReg64 .x0 + 48#64) 3).Valid
  stackY : (copyRegion (s.sp - 144#64) 3).Valid
  disjointX : (copyRegion (s.readReg64 .x0) 3).Disjoint (copyRegion (s.readReg64 .x1) 3)
  disjointZ : (copyRegion (s.readReg64 .x0 + 96#64) 3).Disjoint (copyRegion (s.readReg64 .x1 + 96#64) 3)
  disjointY : (copyRegion (s.readReg64 .x0 + 48#64) 3).Disjoint (copyRegion (s.sp - 144#64) 3)
  grantX : WordGrants (captured s).mem (s.readReg64 .x0) (s.readReg64 .x1) 6
  grantZ : WordGrants (firstCopy s).mem (s.readReg64 .x0 + 96#64) (s.readReg64 .x1 + 96#64) 6
  grantY : WordGrants (secondCopy s).mem (s.readReg64 .x0 + 48#64) (s.sp - 144#64) 6

structure PrefixOutcome (s : Arm64.State) : Prop where
  firstMemory : (firstCopy s).mem = writeWords (captured s).mem (s.readReg64 .x1)
    (fun i => (captured s).mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i))) 6
  secondMemory : (secondCopy s).mem = writeWords (firstCopy s).mem (s.readReg64 .x1 + 96#64)
    (fun i => (firstCopy s).mem.read64 (s.readReg64 .x0 + 96#64 + BitVec.ofNat 64 (8 * i))) 6
  stageMemory : (staged s).mem = writeWords (secondCopy s).mem (s.sp - 144#64)
    (fun i => (secondCopy s).mem.read64 (s.readReg64 .x0 + 48#64 + BitVec.ofNat 64 (8 * i))) 6
  memory : (prepared s).mem = (staged s).mem
  source : (prepared s).readReg64 .x0 = s.sp - 144#64
  destination : (prepared s).readReg64 .x1 = s.readReg64 .x1 + 48#64
  stack : (prepared s).sp = s.sp - 144#64
  pc : (prepared s).pc = s.pc + 144#64
  live : (prepared s).status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem prefix_effect (s : Arm64.State) (g : PrefixGrants s) : PrefixOutcome s := by
  have cap := capture_effect s g.aligned g.frameAligned g.frameWrite
  have x := copy_coordinate (captured s) 0 (by simpa [cap.src] using g.inputX)
    (by simpa [cap.dst] using g.outputX) (by simpa [cap.src, cap.dst] using g.disjointX)
    (by simpa [cap.src, cap.dst] using g.grantX)
  have xmem : (firstCopy s).mem = _ := x.1
  have xsp : (firstCopy s).sp = s.sp - 144#64 := x.2.1.trans cap.stack
  have xsrc : (firstCopy s).readReg64 .x19 = s.readReg64 .x0 := x.2.2.2.2.1.trans cap.src
  have xdst : (firstCopy s).readReg64 .x20 = s.readReg64 .x1 := x.2.2.2.2.2.trans cap.dst
  have z := copy_coordinate (firstCopy s) 96 (by simpa [xsrc] using g.inputZ)
    (by simpa [xdst] using g.outputZ) (by simpa [xsrc, xdst] using g.disjointZ)
    (by simpa [xsrc, xdst] using g.grantZ)
  have zsp : (secondCopy s).sp = s.sp - 144#64 := z.2.1.trans xsp
  have zsrc : (secondCopy s).readReg64 .x19 = s.readReg64 .x0 := z.2.2.2.2.1.trans xsrc
  have zdst : (secondCopy s).readReg64 .x20 = s.readReg64 .x1 := z.2.2.2.2.2.trans xdst
  have y := stage_copy (secondCopy s) (by simpa [zsrc] using g.inputY)
    (by simpa [zsp] using g.stackY) (by simpa [zsrc, zsp] using g.disjointY)
    (by simpa [zsrc, zsp] using g.grantY)
  have actual : prepared s = runDecoded args (staged s) := by
    unfold prepared beforeCall
    simp only [run_append]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [cap.src, cap.dst] using xmem
  · simpa [xsrc, xdst] using z.1
  · simpa [zsrc, zsp] using y.1
  all_goals rw [actual, args_effect]
  · rfl
  · exact y.2.1.trans zsp
  · change (staged s).readReg64 .x20 + 48#64 = _
    exact congrArg (fun p => p + 48#64) (y.2.2.2.2.2.trans zdst)
  · exact y.2.1.trans zsp
  · change (staged s).pc + 8#64 = _
    have yp : (staged s).pc = (secondCopy s).pc + 32#64 := y.2.2.2.1
    have zp : (secondCopy s).pc = (firstCopy s).pc + 32#64 := z.2.2.2.1
    have xp : (firstCopy s).pc = (captured s).pc + 32#64 := x.2.2.2.1
    rw [yp, zp, xp, cap.pc]
    simp [BitVec.add_assoc]
  · exact y.2.2.1.trans (z.2.2.1.trans (x.2.2.1.trans cap.live))

#print axioms prefix_effect
end Crypto.BlsG1Neg.ARM64Actual
