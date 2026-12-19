import Proofs.BlsPairingCheck.RISCVPairs
import Proofs.BlsPairingCheck.RISCVConjugate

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

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

theorem Entered.conj_pair (h : Related start other)
    (c d : BlsFp12Conjugate.RISCV64.AmbientInvocation (conjBase start.pc))
    (a : Entered start sc l i k .conj c.cpu) (b : Entered other rc l i k .conj d.cpu) :
    ∃ u v es, es.length ≤ 818 ∧
      Path start sc c.cpu es u ∧ Path other rc d.cpu es v ∧
      (Returned c.cpu u ∧
      BlsFp12Mul.values (memory u) l.queue =
        BlsFp12Conjugate.ethlibReference (BlsFp12Mul.element (memory c.cpu) l.temp) ∧
      Effect l.conjugate (BlsFp12Conjugate.RISCV64.stack c.cpu) (memory c.cpu) (memory u)) ∧
      (Returned d.cpu v ∧
      BlsFp12Mul.values (memory v) l.queue =
        BlsFp12Conjugate.ethlibReference (BlsFp12Mul.element (memory d.cpu) l.temp) ∧
      Effect l.conjugate (BlsFp12Conjugate.RISCV64.stack d.cpu) (memory d.cpu) (memory v)) := by
  obtain ⟨stackEq,linkEq,pcEq⟩ := Entered.common h a b
  have al : ConjArgs l c.cpu := a.args
  have ar : ConjArgs l d.cpu := b.args
  have srcEq := al.input.trans ar.input.symm
  have dstEq := al.output.trans ar.output.symm
  have same : BlsFp12Conjugate.RISCV64.SamePublic c.cpu d.cpu :=
    ⟨pcEq,stackEq,linkEq,dstEq,srcEq⟩
  obtain ⟨u,v,es,n,left,right,p,q,f,g⟩ := BlsFp12Conjugate.RISCV64.serial_pair c d same
  exact ⟨u,v,nativeEvents es,by simp only [nativeEvents,List.length_map,n,le_refl],
    .conj a.target a.perm c.placed left,.conj b.target b.perm d.placed right,
    al.outcome p f,ar.outcome q g⟩

#print axioms Entered.conj_pair

end Crypto.BlsPairingCheck.RISCV64
