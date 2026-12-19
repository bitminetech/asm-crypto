import Proofs.BlsPairingCheck.X86Launch
import Proofs.BlsPairingCheck.X86AffineCall
import Proofs.BlsPairingCheck.X86Product

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

structure Related (start other : X86.Cpu) : Prop where
  pc : start.rip = other.rip
  stack : X86_64.stack start = X86_64.stack other

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}

theorem Entered.common (h : Related start other)
    (a : Entered start auth l i k site s) (d : Entered other rights l i k site t) :
    s.regs.get .rsp = t.regs.get .rsp ∧
    s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp) ∧ s.rip = t.rip :=
  ⟨a.stack.trans (by rw [h.stack];exact d.stack.symm),
   a.link.trans (by rw [h.pc];exact d.link.symm),a.target.trans (by rw [h.pc];exact d.target.symm)⟩

theorem Entered.g1_pair (h : Related start other)
    (c d : BlsG1Affine.X86_64.Invocation (g1Base start.rip))
    (one : Subset c.authority auth) (two : Subset d.authority rights)
    (a : Entered start auth l i k .g1 c.cpu) (b : Entered other rights l i k .g1 d.cpu) :
    ∃ u v es, es.length ≤ BlsG1Affine.X86_64.instructionBound ∧
      Path start auth c.cpu es u ∧ Path other rights d.cpu es v ∧
      BlsG1Affine.X86_64.SerialResult c u ∧ BlsG1Affine.X86_64.SerialResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : G1Args l i k c.cpu := a.args
  have ar : G1Args l i k d.cpu := b.args
  have same : BlsG1Affine.X86_64.Public c.cpu d.cpu :=
    ⟨al.input.trans ar.input.symm,al.output.trans ar.output.symm,stackEq,linkEq⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsG1Affine.X86_64.paired c d same
  exact ⟨u,v,es,limit,.g1 one a.target left,.g1 two b.target right,p,q⟩

theorem Entered.g2_pair (h : Related start other)
    (c d : BlsG2Affine.X86_64.Invocation (g2Base start.rip))
    (one : Subset c.authority auth) (two : Subset d.authority rights)
    (a : Entered start auth l i k .g2 c.cpu) (b : Entered other rights l i k .g2 d.cpu) :
    ∃ u v es, es.length ≤ BlsG2Affine.X86_64.instructionBound ∧
      Path start auth c.cpu es u ∧ Path other rights d.cpu es v ∧
      BlsG2Affine.X86_64.SerialResult c u ∧ BlsG2Affine.X86_64.SerialResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : G2Args l i k c.cpu := a.args.1
  have ar : G2Args l i k d.cpu := b.args.1
  have same : BlsG2Affine.X86_64.Public c.cpu d.cpu :=
    ⟨al.input.trans ar.input.symm,al.output.trans ar.output.symm,stackEq,linkEq⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsG2Affine.X86_64.paired c d same
  exact ⟨u,v,es,limit,.g2 one a.target left,.g2 two b.target right,p,q⟩

theorem Entered.mul_pair (h : Related start other)
    (c d : BlsFp12MulStandard.X86_64.Invocation (mulBase start.rip))
    (one : Subset c.authority auth) (two : Subset d.authority rights)
    (a : Entered start auth l i k .mul c.cpu) (b : Entered other rights l i k .mul d.cpu) :
    ∃ u v es, es.length ≤ BlsFp12MulStandard.X86_64.instructionBound ∧
      Path start auth c.cpu es u ∧ Path other rights d.cpu es v ∧
      BlsFp12MulStandard.X86_64.SerialResult c u ∧ BlsFp12MulStandard.X86_64.SerialResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : MulArgs l c.cpu := a.args
  have ar : MulArgs l d.cpu := b.args
  have same : BlsFp12MulStandard.X86_64.Public c.cpu d.cpu :=
    ⟨al.left.trans ar.left.symm,al.right.trans ar.right.symm,al.output.trans ar.output.symm,stackEq,linkEq⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsFp12MulStandard.X86_64.paired c d same
  exact ⟨u,v,es,limit,.mul one a.target left,.mul two b.target right,p,q⟩

#print axioms Entered.common
#print axioms Entered.g1_pair
#print axioms Entered.g2_pair
#print axioms Entered.mul_pair

end Crypto.BlsPairingCheck.X86_64
