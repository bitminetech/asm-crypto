import Proofs.BlsPairingCheck.ARMLaunch
import Proofs.BlsPairingCheck.ARMAffineCall
import Proofs.BlsPairingCheck.ARMProduct

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

structure Related (start other : Arm64.State) : Prop where
  pc : start.pc = other.pc
  stack : ARM64.stack start = ARM64.stack other

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}

theorem Entered.common (h : Related start other)
    (a : Entered start l i k site s) (d : Entered other l i k site t) :
    s.sp = t.sp ∧
    s.readReg64 .lr = t.readReg64 .lr ∧ s.pc = t.pc :=
  ⟨a.stack.trans (by rw [h.stack];exact d.stack.symm),
   a.link.trans (by rw [h.pc];exact d.link.symm),a.target.trans (by rw [h.pc];exact d.target.symm)⟩

theorem path_base {b d : Word} (eq : b = d) (path : Path b s es t) : Path d s es t := eq ▸ path

theorem Entered.g1_pair (h : Related start other)
    (c d : BlsG1Affine.ARM64.Invocation (g1Base start.pc))
    (a : Entered start l i k .g1 c.cpu) (b : Entered other l i k .g1 d.cpu) :
    ∃ u v es, es.length ≤ BlsG1Affine.ARM64.instructionBound ∧
      Path start.pc c.cpu es u ∧ Path other.pc d.cpu es v ∧
      BlsG1Affine.ARM64.SerialResult c u ∧ BlsG1Affine.ARM64.SerialResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : G1Args l i k c.cpu := a.args
  have ar : G1Args l i k d.cpu := b.args
  have same : BlsG1Affine.ARM64.SamePublic c.cpu d.cpu :=
    ⟨stackEq,al.input.trans ar.input.symm,al.output.trans ar.output.symm,linkEq⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsG1Affine.ARM64.paired c d same
  have back := lift_g1 (base := start.pc) right
  exact ⟨u,v,es,limit,lift_g1 left,path_base h.pc back,p,q⟩

theorem Entered.g2_pair (h : Related start other)
    (c d : BlsG2Affine.ARM64.Invocation (g2Base start.pc))
    (a : Entered start l i k .g2 c.cpu) (b : Entered other l i k .g2 d.cpu) :
    ∃ u v es, es.length ≤ BlsG2Affine.ARM64.instructionBound ∧
      Path start.pc c.cpu es u ∧ Path other.pc d.cpu es v ∧
      BlsG2Affine.ARM64.SerialResult c u ∧ BlsG2Affine.ARM64.SerialResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : G2Args l i k c.cpu := a.args.1
  have ar : G2Args l i k d.cpu := b.args.1
  have same : BlsG2Affine.ARM64.SamePublic c.cpu d.cpu :=
    ⟨stackEq,al.input.trans ar.input.symm,al.output.trans ar.output.symm,linkEq⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsG2Affine.ARM64.paired c d same
  have back := lift_g2 (base := start.pc) right
  exact ⟨u,v,es,limit,lift_g2 left,path_base h.pc back,p,q⟩

theorem Entered.mul_pair (h : Related start other)
    (c d : BlsFp12MulStandard.ARM64.Invocation (mulBase start.pc))
    (a : Entered start l i k .mul c.cpu) (b : Entered other l i k .mul d.cpu) :
    ∃ u v es, es.length ≤ BlsFp12MulStandard.ARM64.instructionBound ∧
      Path start.pc c.cpu es u ∧ Path other.pc d.cpu es v ∧
      BlsFp12MulStandard.ARM64.SerialResult c u ∧ BlsFp12MulStandard.ARM64.SerialResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : MulArgs l c.cpu := a.args
  have ar : MulArgs l d.cpu := b.args
  have same : BlsFp12MulStandard.ARM64.SamePublic c.cpu d.cpu :=
    ⟨stackEq,al.left.trans ar.left.symm,al.right.trans ar.right.symm,al.output.trans ar.output.symm,linkEq⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsFp12MulStandard.ARM64.paired c d same
  have back := lift_mul (base := start.pc) right
  exact ⟨u,v,es,limit,lift_mul left,path_base h.pc back,p,q⟩

#print axioms Entered.common
#print axioms path_base
#print axioms Entered.g1_pair
#print axioms Entered.g2_pair
#print axioms Entered.mul_pair

end Crypto.BlsPairingCheck.ARM64
