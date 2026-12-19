import Proofs.BlsPairingCheck.ARMPairs
import Proofs.BlsFp12Conjugate.ARMEqual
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


open Crypto.BlsFp12Mul.ARM64 (view view_mem readFp6_view restore_linked_path)
open Crypto.BlsFp12Conjugate.ARM64 (AmbientInvocation scopeAt scoped_entry frameRegion)

private theorem scoped_conj_pair (h : Related start other)
    (c d : BlsFp12Conjugate.ARM64.Invocation (conjBase start.pc))
    (al : ConjArgs l c.cpu) (ar : ConjArgs l d.cpu)
    (stackEq : c.cpu.sp = d.cpu.sp) (linkEq : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr) :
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


private theorem full_result {base : Word} (a : ConjArgs l s)
    (outside : ∀ p, ¬(scopeAt base s).exclusive p → t.mem.cells p = s.mem.cells p)
    (r : Returned (view (scopeAt base s) s) (view (scopeAt base s) t))
    (eq : BlsFp12Mul.values (view (scopeAt base s) t).mem l.queue =
      BlsFp12Conjugate.ethlibReference (BlsFp12Mul.element (view (scopeAt base s) s).mem l.temp)) :
    Returned s t ∧ BlsFp12Mul.values (memory t) l.queue =
      BlsFp12Conjugate.ethlibReference (BlsFp12Mul.element (memory s) l.temp) ∧
      Effect l.conjugate (frameRegion s) (memory s) (memory t) := by
  have z := r.kept
  refine ⟨⟨⟨z.x19,z.x22,z.x25,z.x20,z.x21,z.x23,z.x24,z.x26,z.x18,z.x27,z.x28,z.x29,
    z.vregs,z.fpsr,z.tpidrEl0⟩,r.pc,r.sp,r.live⟩,?_,?_⟩
  · simp only [BlsFp12Mul.values,BlsFp12Mul.element,view_mem,readFp6_view] at eq
    exact eq
  · intro p o f
    apply outside
    rintro (hit|hit)
    · rw [show targetAddr s = l.queue from a.output] at hit
      exact o hit
    · exact f hit

theorem Entered.conj_pair (h : Related start other)
    (c d : BlsFp12Conjugate.ARM64.AmbientInvocation (conjBase start.pc))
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
  obtain ⟨sp,link,_⟩ := Entered.common h a b
  have al : ConjArgs l c.cpu := a.args
  have ar : ConjArgs l d.cpu := b.args
  obtain ⟨x,hx⟩ := scoped_entry c
  obtain ⟨y,hy⟩ := scoped_entry d
  have r := scoped_conj_pair (l := l) h x y
    (by rw [hx];exact ⟨al.input,al.output⟩) (by rw [hy];exact ⟨ar.input,ar.output⟩)
    (by rw [hx,hy];exact sp) (by rw [hx,hy];exact link)
  rw [hx,hy] at r
  obtain ⟨u,v,e,count,left,right,⟨lr,lv,_⟩,rr,rv,_⟩ := r
  obtain ⟨j,p,rfl,fx⟩ := restore_linked_path (scope := scopeAt _ c.cpu) left c.cpu rfl
  obtain ⟨k,q,rfl,fy⟩ := restore_linked_path (scope := scopeAt _ d.cpu) right d.cpu rfl
  exact ⟨j,k,e,count,p,q,full_result al fx lr lv,full_result ar fy rr rv⟩

#print axioms Entered.conj_pair

end Crypto.BlsPairingCheck.ARM64
