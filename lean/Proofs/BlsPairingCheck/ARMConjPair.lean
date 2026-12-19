import Proofs.BlsPairingCheck.ARMPairs
import Proofs.BlsPairingCheck.ARMConjugate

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

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.BlsFp12Conjugate.ARM64 (Invocation complete sourceAddr targetAddr serial_platform
  prepared_effect ready_callee return_from_callee serial_abi actual_path serial_words serial_outside
  SamePublic public_trace prepared)

attribute [local irreducible] complete BlsFp12Conjugate.ARM64.prepared

private theorem path {base : Word} (c : Invocation base) :
    ∃ a b d, BlsFp12Conjugate.ARM64.Path c a b d := by
  have p := prepared_effect c
  have ready := ready_callee c p
  have done := return_from_callee ready
  exact actual_path c p ready done (serial_abi p ready done)


theorem Entered.conj_pair (h : Related start other)
    (c d : BlsFp12Conjugate.ARM64.Invocation (conjBase start.pc))
    (a : Entered start l i k .conj c.cpu) (b : Entered other l i k .conj d.cpu) :
    ∃ u v es, es.length ≤ BlsFp12Conjugate.ARM64.stepBound ∧
      Path start.pc c.cpu es u ∧ Path other.pc d.cpu es v ∧
      (Returned c.cpu u ∧
      BlsFp12Mul.values (memory u) l.queue =
        BlsFp12Conjugate.ethlibReference (BlsFp12Mul.element (memory c.cpu) l.temp) ∧
      Effect l.conjugate (BlsFp12Conjugate.ARM64.frameRegion c.cpu) (memory c.cpu) (memory u)) ∧
      (Returned d.cpu v ∧
      BlsFp12Mul.values (memory v) l.queue =
        BlsFp12Conjugate.ethlibReference (BlsFp12Mul.element (memory d.cpu) l.temp) ∧
      Effect l.conjugate (BlsFp12Conjugate.ARM64.frameRegion d.cpu) (memory d.cpu) (memory v)) := by
  obtain ⟨stackEq,linkEq,pcEq⟩ := Entered.common h a b
  have al : ConjArgs l c.cpu := a.args
  have ar : ConjArgs l d.cpu := b.args
  have srcEq := al.input.trans ar.input.symm
  have dstEq := al.output.trans ar.output.symm
  have same : SamePublic c d := ⟨stackEq,srcEq,dstEq,linkEq⟩
  obtain ⟨_,_,_,x⟩ := path c
  obtain ⟨_,_,_,y⟩ := path d
  have run := lift_conj (base := start.pc) y.linked
  rw [← public_trace same x y] at run
  refine ⟨_,_,_,?_,lift_conj x.linked,path_base h.pc run,al.outcome (c := c),ar.outcome (c := d)⟩
  simp only [List.length_append,List.length_singleton,x.prefixRun.event_count,
    x.calleeRun.event_count,x.suffixRun.event_count]
  decide +kernel

#print axioms Entered.conj_pair

end Crypto.BlsPairingCheck.ARM64
