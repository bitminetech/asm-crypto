import Proofs.BlsPairingCheck.RISCVLaunch
import Proofs.BlsPairingCheck.RISCVAffineCall
import Proofs.BlsPairingCheck.RISCVProduct

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

structure Related (start other : Crypto.RISCV64.CPU) : Prop where
  pc : start.pc = other.pc
  stack : RISCV64.stack start = RISCV64.stack other

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

theorem Entered.common (h : Related start other)
    (a : Entered start sc l i k site s) (d : Entered other rc l i k site t) :
    s.reg 2 = t.reg 2 ∧
    s.reg 1 = t.reg 1 ∧ s.pc = t.pc :=
  ⟨a.stack.trans (by rw [h.stack];exact d.stack.symm),
   a.link.trans (by rw [h.pc];exact d.link.symm),a.target.trans (by rw [h.pc];exact d.target.symm)⟩

theorem Entered.g1_pair (h : Related start other)
    (c d : BlsG1Affine.RISCV64.Invocation (g1Base start.pc))
    (one : c.ambient = sc) (two : d.ambient = rc)
    (a : Entered start sc l i k .g1 c.cpu) (b : Entered other rc l i k .g1 d.cpu) :
    ∃ u v es, es.length ≤ BlsG1Affine.RISCV64.instructionBound ∧
      Path start sc c.cpu es u ∧ Path other rc d.cpu es v ∧
      BlsG1Affine.RISCV64.SerialResult c u ∧ BlsG1Affine.RISCV64.SerialResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : G1Args l i k c.cpu := a.args
  have ar : G1Args l i k d.cpu := b.args
  have same : BlsG1Affine.RISCV64.Public c.cpu d.cpu :=
    ⟨al.input.trans ar.input.symm,al.output.trans ar.output.symm,stackEq,linkEq⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsG1Affine.RISCV64.paired c d same
  exact ⟨u,v,nativeEvents es,by simpa only [nativeEvents,List.length_map] using limit,
    .g1 a.target one left,.g1 b.target two right,p,q⟩

theorem Entered.g2_pair (h : Related start other)
    (c d : BlsG2Affine.RISCV64.Invocation (g2Base start.pc))
    (one : c.ambient = sc) (two : d.ambient = rc)
    (a : Entered start sc l i k .g2 c.cpu) (b : Entered other rc l i k .g2 d.cpu) :
    ∃ u v es, es.length ≤ BlsG2Affine.RISCV64.instructionBound ∧
      Path start sc c.cpu es u ∧ Path other rc d.cpu es v ∧
      BlsG2Affine.RISCV64.SerialResult c u ∧ BlsG2Affine.RISCV64.SerialResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : G2Args l i k c.cpu := a.args.1
  have ar : G2Args l i k d.cpu := b.args.1
  have same : BlsG2Affine.RISCV64.Public c.cpu d.cpu :=
    ⟨al.input.trans ar.input.symm,al.output.trans ar.output.symm,stackEq,linkEq⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsG2Affine.RISCV64.paired c d same
  exact ⟨u,v,nativeEvents es,by simpa only [nativeEvents,List.length_map] using limit,
    .g2 a.target one left,.g2 b.target two right,p,q⟩

theorem Entered.mul_pair (h : Related start other)
    (c d : BlsFp12MulStandard.RISCV64.Invocation (mulBase start.pc))
    (one : c.ambient = sc) (two : d.ambient = rc)
    (a : Entered start sc l i k .mul c.cpu) (b : Entered other rc l i k .mul d.cpu) :
    ∃ u v es, es.length ≤ BlsFp12MulStandard.RISCV64.instructionBound ∧
      Path start sc c.cpu es u ∧ Path other rc d.cpu es v ∧
      BlsFp12MulStandard.RISCV64.SerialResult c u ∧ BlsFp12MulStandard.RISCV64.SerialResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : MulArgs l c.cpu := a.args
  have ar : MulArgs l d.cpu := b.args
  have same : BlsFp12MulStandard.RISCV64.Public c.cpu d.cpu :=
    ⟨al.left.trans ar.left.symm,al.right.trans ar.right.symm,al.output.trans ar.output.symm,stackEq,linkEq⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsFp12MulStandard.RISCV64.paired c d same
  exact ⟨u,v,nativeEvents es,by simpa only [nativeEvents,List.length_map] using limit,
    .mul a.target one left,.mul b.target two right,p,q⟩

#print axioms Entered.common
#print axioms Entered.g1_pair
#print axioms Entered.g2_pair
#print axioms Entered.mul_pair

end Crypto.BlsPairingCheck.RISCV64
