import Proofs.BlsPairingCheck.X86Pairs
import Proofs.BlsPairingCheck.X86Conjugate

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

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12Conjugate.X86_64 (Invocation complete prepared_effect_of ready_callee after_neg
  serial_abi serial_words serial_outside input output native_path Routes public_trace)

attribute [local irreducible] complete

omit [FeatureProfile] in
private theorem conjugate_run {base : Word} (c : Invocation base) :
    ∃ t : BlsFp12Conjugate.X86_64.Trace, Routes c.cpu c.borrowed t ∧
      BlsFp12Conjugate.X86_64.Path c.cpu c.borrowed c.cpu t.events (complete c.cpu) := by
  have p := prepared_effect_of c.cpu c.boundary
  have ready := ready_callee c.cpu c.boundary p
  have done := after_neg c.cpu ready
  exact native_path c.cpu c.boundary c.grants c.mapped p ready done (serial_abi c.cpu c.boundary p ready done)


theorem Entered.conj_pair (h : Related start other)
    (c d : BlsFp12Conjugate.X86_64.Invocation (conjBase start.rip))
    (one : Subset c.borrowed auth) (two : Subset d.borrowed rights)
    (a : Entered start auth l i k .conj c.cpu) (b : Entered other rights l i k .conj d.cpu) :
    ∃ u v es, es.length ≤ 483 ∧
      Path start auth c.cpu es u ∧ Path other rights d.cpu es v ∧
      (Returned c.cpu u ∧
      BlsFp12Mul.values (memory u) l.queue =
        BlsFp12Conjugate.ethlibReference (BlsFp12Mul.element (memory c.cpu) l.temp) ∧
      Effect l.conjugate (BlsFp12Conjugate.X86_64.stack c.cpu) (memory c.cpu) (memory u)) ∧
      (Returned d.cpu v ∧
      BlsFp12Mul.values (memory v) l.queue =
        BlsFp12Conjugate.ethlibReference (BlsFp12Mul.element (memory d.cpu) l.temp) ∧
      Effect l.conjugate (BlsFp12Conjugate.X86_64.stack d.cpu) (memory d.cpu) (memory v)) := by
  obtain ⟨stackEq,linkEq,pcEq⟩ := Entered.common h a b
  have al : ConjArgs l c.cpu := a.args
  have ar : ConjArgs l d.cpu := b.args
  have srcEq := al.input.trans ar.input.symm
  have dstEq := al.output.trans ar.output.symm
  have same : BlsFp12Conjugate.X86_64.SamePublic c.cpu d.cpu :=
    ⟨pcEq,stackEq,dstEq,srcEq,linkEq⟩
  obtain ⟨p,u,left⟩ := conjugate_run c
  obtain ⟨q,v,right⟩ := conjugate_run d
  rw [← public_trace u v c.boundary d.boundary same] at right
  exact ⟨_,_,p.events,by rw [u.count],.conj one a.target left,.conj two b.target right,
    al.outcome (c := c),ar.outcome (c := d)⟩

#print axioms Entered.conj_pair

end Crypto.BlsPairingCheck.X86_64
