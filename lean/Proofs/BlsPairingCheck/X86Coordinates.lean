import Proofs.BlsPairingCheck.X86Ports
import Proofs.BlsG1Affine.X86Paired
import Proofs.BlsG2Affine.X86Paired
import Proofs.BlsMillerLoop.X86FieldEntry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpMul.X86_64 (readLimbs)

variable {s t : X86.Cpu} {l : Layout} {i k : Nat} {base : Word} {p : Pair}

theorem read_limb (s : X86.Cpu) (a : Word) :
    readLimbs s.mem a = readWords (memory s) a := BlsMillerLoop.X86_64.limbs _ _

theorem G1Args.point (h : G1Args l i k s) :
    BlsG1Affine.X86_64.inputPoint s = (readPair (memory s) (l.current i)).p := by
  change (⟨(readLimbs s.mem (s.regs.get .rdi + 0#64)).bytes,(readLimbs s.mem (s.regs.get .rdi + 48#64)).bytes,
    (readLimbs s.mem (s.regs.get .rdi + 96#64)).bytes⟩ : BlsG1Neg.Point) = _
  simp only [h.input,BitVec.add_zero,read_limb]
  rfl

theorem G2Args.point (h : G2Args l i k s) :
    BlsG2Affine.X86_64.inputPoint s = (readPair (memory s) (l.current i)).q := by
  change (⟨(readFp2 (memory s) (s.regs.get .rdi + 0#64)).bytes,
    (readFp2 (memory s) (s.regs.get .rdi + 96#64)).bytes,
    (readFp2 (memory s) (s.regs.get .rdi + 192#64)).bytes⟩ : BlsG2Neg.Point) = _
  rw [h.input,BitVec.add_zero]
  rfl

theorem G1Args.output_value (h : G1Args l i k s) (t : X86.Cpu) :
    BlsG1Affine.X86_64.outputValue s t = (readFp2 (memory t) (l.row k + 192#64)).values := by
  change ((readLimbs t.mem (s.regs.get .rsi + 0#64)).value,(readLimbs t.mem (s.regs.get .rsi + 48#64)).value) = _
  simp only [h.output,BitVec.add_zero,read_limb]
  rfl

theorem G2Args.output_value (h : G2Args l i k s) (t : X86.Cpu) :
    BlsG2Affine.X86_64.outputValue s t =
      ((readFp2 (memory t) (l.row k)).values,(readFp2 (memory t) (l.row k + 96#64)).values) := by
  change (((readLimbs t.mem (s.regs.get .rsi + 0#64)).value, (readLimbs t.mem ((s.regs.get .rsi + 0#64) + 48#64)).value),
    ((readLimbs t.mem (s.regs.get .rsi + 96#64)).value, (readLimbs t.mem ((s.regs.get .rsi + 96#64) + 48#64)).value)) = _
  simp only [h.output,BitVec.add_zero,read_limb]
  rfl

theorem G1Args.result [BlsG1Affine.X86_64.FeatureProfile] {call : BlsG1Affine.X86_64.Invocation base}
    (h : G1Args l i k call.cpu)
    (point : readPair (memory call.cpu) (l.current i) = p)
    (r : BlsG1Affine.X86_64.SerialResult call t) :
    G1Result (memory t) (l.row k) p := by
  have z := r.value
  rw [h.point,point,h.output_value] at z
  exact z

theorem G2Args.result [BlsG2Affine.X86_64.FeatureProfile] {call : BlsG2Affine.X86_64.Invocation base}
    (h : G2Args l i k call.cpu)
    (point : readPair (memory call.cpu) (l.current i) = p)
    (r : BlsG2Affine.X86_64.SerialResult call t) :
    G2Result (memory t) (l.row k) p := by
  have z := r.value
  rw [h.point,point,h.output_value] at z
  exact z

#print axioms read_limb
#print axioms G1Args.point
#print axioms G2Args.point
#print axioms G1Args.output_value
#print axioms G2Args.output_value
#print axioms G1Args.result
#print axioms G2Args.result

end Crypto.BlsPairingCheck.X86_64
