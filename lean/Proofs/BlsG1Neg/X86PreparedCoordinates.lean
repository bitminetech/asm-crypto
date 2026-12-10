import Proofs.BlsG1Neg.X86CoordinateRegions

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (coordinate)
open Crypto.BlsFpNeg.X86_64.Standard (memoryWords)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Invocation.preparedX {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    memoryWords (prepared c.cpu) (coordinate (xDestination c.cpu) 0) =
      memoryWords c.cpu (coordinate (xSource c.cpu) 0) := by
  let s := c.cpu
  let d := c.yDomain
  let m0 := (pushed s).mem
  let m1 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m0 (xSource s) (xDestination s)
  let m2 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m1 (zSource s) (zDestination s)
  let m3 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m2 (ySource s) (stageAddress s)
  let x := coordinate (xDestination s) 0
  let xsrc := coordinate (xSource s) 0
  have xValid := c.outputValid 0
  have stageKeep : memoryWords {s with mem := m3} x = memoryWords {s with mem := m2} x :=
    copied_preserves_words {s with mem := m2} x (ySource s) (stageAddress s)
      xValid d.yValid d.stageValid d.yStage (c.outputStage 0)
  have zKeep : memoryWords {s with mem := m2} x = memoryWords {s with mem := m1} x := by
    apply copied_preserves_words {s with mem := m1} x (zSource s) (zDestination s)
      xValid d.zSrcValid d.zDstValid d.zDisjoint
    simpa [x, s, zDestination, xDestination, coordinate] using c.outputCoordinates (i := 0) (j := 2) (by decide)
  have copied : memoryWords {s with mem := m1} x = memoryWords {s with mem := m0} xsrc := by
    simpa [m1, x, xsrc, xSource, xDestination, coordinate] using
      copied_words {s with mem := m0} (xSource s) (xDestination s) d.xSrcValid d.xDstValid d.xDisjoint
  have saved : memoryWords (pushed s) xsrc = memoryWords s xsrc :=
    push_preserves_words s xsrc (c.sourceValid 0) d.savedValid (c.sourceSaved 0)
  have memory := prefix_memory s c.live
  have read := congrArg (fun m => memoryWords {s with mem := m} x) memory
  have first : memoryWords (prepared s) x = memoryWords {s with mem := m3} x := by
    simpa only [memoryWords, m0, m1, m2, m3, xSource, xDestination, zSource, zDestination,
      ySource, stageAddress, BitVec.add_zero] using read
  exact first.trans (stageKeep.trans (zKeep.trans (copied.trans saved)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Invocation.preparedZ {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    memoryWords (prepared c.cpu) (coordinate (xDestination c.cpu) 2) =
      memoryWords c.cpu (coordinate (xSource c.cpu) 2) := by
  let s := c.cpu
  let d := c.yDomain
  let m0 := (pushed s).mem
  let m1 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m0 (xSource s) (xDestination s)
  let m2 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m1 (zSource s) (zDestination s)
  let m3 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m2 (ySource s) (stageAddress s)
  let z := coordinate (xDestination s) 2
  let zsrc := coordinate (xSource s) 2
  have zValid := c.outputValid 2
  have stageKeep : memoryWords {s with mem := m3} z = memoryWords {s with mem := m2} z :=
    copied_preserves_words {s with mem := m2} z (ySource s) (stageAddress s)
      zValid d.yValid d.stageValid d.yStage (c.outputStage 2)
  have copied : memoryWords {s with mem := m2} z = memoryWords {s with mem := m1} zsrc := by
    simpa [m2, z, zsrc, zSource, zDestination, xSource, xDestination, coordinate] using
      copied_words {s with mem := m1} (zSource s) (zDestination s) d.zSrcValid d.zDstValid d.zDisjoint
  have xKeep : memoryWords {s with mem := m1} zsrc = memoryWords {s with mem := m0} zsrc := by
    apply copied_preserves_words {s with mem := m0} zsrc (xSource s) (xDestination s)
      (c.sourceValid 2) d.xSrcValid d.xDstValid d.xDisjoint
    simpa [xDestination, coordinate] using c.sourceOutput 2 0
  have saved : memoryWords (pushed s) zsrc = memoryWords s zsrc :=
    push_preserves_words s zsrc (c.sourceValid 2) d.savedValid (c.sourceSaved 2)
  have memory := prefix_memory s c.live
  have read := congrArg (fun m => memoryWords {s with mem := m} z) memory
  have first : memoryWords (prepared s) z = memoryWords {s with mem := m3} z := by
    simpa only [memoryWords, m0, m1, m2, m3, xSource, xDestination, zSource, zDestination,
      ySource, stageAddress, BitVec.add_zero] using read
  exact first.trans (stageKeep.trans (copied.trans (xKeep.trans saved)))

#print axioms Invocation.preparedX
#print axioms Invocation.preparedZ
end Crypto.BlsG1Neg.X86Profiles
