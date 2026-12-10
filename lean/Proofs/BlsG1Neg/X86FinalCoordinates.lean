import Proofs.BlsG1Neg.X86PreparedCoordinates
import Proofs.BlsG1Neg.EthLibBridge

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (coordinate)
open Crypto.BlsFpNeg.X86_64.Standard (memoryWords writeWords)
open Crypto.X86_64 (byteView byteView_read64)

theorem words_view (s : Cpu) (p : Val) : memoryWords s p =
    Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) p := by
  simp only [memoryWords, Crypto.BlsFpNeg.ARM64.readWords, byteView_read64]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Invocation.calledCoordinate {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Fin 3) :
    memoryWords (called accelerated c.cpu) (coordinate (xDestination c.cpu) i) =
      memoryWords (prepared c.cpu) (coordinate (xDestination c.cpu) i) := by
  have pre := prefix_public c.cpu c.live
  have slot : (prepared c.cpu).regs.get .rsp - 8#64 = linkAddress c.cpu := by
    rw [pre.2.2.1]
    simp [linkAddress, BitVec.sub_sub]
  have keep := write_link_preserves_words (prepared c.cpu) (coordinate (xDestination c.cpu) i)
    (linkAddress c.cpu) (base + 291#64) (c.outputValid i) c.yDomain.linkValid (c.outputLink i)
  rw [call_effect accelerated base c.cpu c.pc c.live c.childCanonical, slot]
  exact keep

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Invocation.finalCoordinate {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (i : Fin 3) (different : i ≠ 1) :
    memoryWords (complete accelerated c.cpu) (coordinate (xDestination c.cpu) i) =
      memoryWords (prepared c.cpu) (coordinate (xDestination c.cpu) i) := by
  have effect := c.childSerial.1
  have separate := Crypto.BlsG1Neg.other_coordinate_words
    (m := byteView (called accelerated c.cpu).mem) (base := xDestination c.cpu)
    (i := i) (j := 1) (Crypto.BlsFpNeg.X86_64.Standard.nthWord
      (Crypto.BlsFpNeg.negateWords (memoryWords c.cpu (ySource c.cpu)))) c.destinationExtent different
  rw [words_view, c.serialReturn.2.2.2.2, effect]
  have calledEq : Crypto.BlsFpNeg.ARM64.readWords (byteView (called accelerated c.cpu).mem)
      (coordinate (xDestination c.cpu) i) = memoryWords (prepared c.cpu) (coordinate (xDestination c.cpu) i) := by
    rw [← words_view]
    exact c.calledCoordinate i
  rw [← calledEq]
  simpa [writeWords, xDestination, coordinate] using separate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Invocation.serialValue {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    Crypto.BlsG1Neg.Result
      (Crypto.BlsG1Neg.ARM64.pointAt (byteView c.cpu.mem) (xSource c.cpu))
      (Crypto.BlsG1Neg.ARM64.pointAt (byteView (complete accelerated c.cpu).mem) (xDestination c.cpu)) := by
  apply Crypto.BlsG1Neg.result_of_coordinates
  · unfold Crypto.BlsG1Neg.ARM64.pointAt
    exact congrArg Crypto.BlsFpNeg.Words.bytes (by
      rw [← words_view, ← words_view, c.finalCoordinate 0 (by decide), c.preparedX])
  · unfold Crypto.BlsG1Neg.ARM64.pointAt Crypto.BlsFpNeg.Result
    have y : Crypto.BlsFpNeg.ARM64.readWords (byteView (complete accelerated c.cpu).mem)
        (coordinate (xDestination c.cpu) 1) = Crypto.BlsFpNeg.negateWords (memoryWords c.cpu (ySource c.cpu)) := by
      rw [c.serialReturn.2.2.2.2, c.childSerial.1]
      simpa [writeWords, xDestination, coordinate, Crypto.BlsFpNeg.X86_64.Standard.nthWord,
        Crypto.BlsFpNeg.ARM64.nthWord] using
        Crypto.BlsG1Neg.fp_words_written (byteView (called accelerated c.cpu).mem)
          (c.cpu.regs.get .rsi + 48#64) (Crypto.BlsFpNeg.negateWords (memoryWords c.cpu (ySource c.cpu)))
    rw [y]
    have answer := Crypto.BlsFpNeg.negateWords_reference (memoryWords c.cpu (ySource c.cpu)) c.yCanonical
    simpa [Crypto.BlsFpNeg.Result, words_view, ySource, xSource, coordinate] using answer
  · unfold Crypto.BlsG1Neg.ARM64.pointAt
    exact congrArg Crypto.BlsFpNeg.Words.bytes (by
      rw [← words_view, ← words_view, c.finalCoordinate 2 (by decide), c.preparedZ])

theorem Invocation.serialEthLib {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    let input := Crypto.BlsG1Neg.ARM64.pointAt (byteView c.cpu.mem) (xSource c.cpu)
    let output := Crypto.BlsG1Neg.ARM64.pointAt (byteView (complete accelerated c.cpu).mem) (xDestination c.cpu)
    (EthLib.Base.ByteOrder.ofLE output.x, EthLib.Base.ByteOrder.ofLE output.y,
      EthLib.Base.ByteOrder.ofLE output.z) =
        Crypto.BlsG1Double.coordinates (EthLib.Cryptography.Bls.G1.neg (Crypto.BlsG1Double.decode input)) := by
  exact Crypto.BlsG1Neg.result_ethlib c.point c.serialValue

#print axioms Invocation.serialEthLib
#print axioms Invocation.finalCoordinate
#print axioms Invocation.serialValue
end Crypto.BlsG1Neg.X86Profiles
