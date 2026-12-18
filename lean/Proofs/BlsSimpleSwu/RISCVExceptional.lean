import Proofs.BlsSimpleSwu.RISCVDecide
import Proofs.BlsSimpleSwu.RISCVBranchReplay
import Proofs.BlsSimpleSwu.RISCVInverse

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul (fromFp2 product product_reduced reduced toFp2)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)

variable {base : Addr} {s t u v : CPU}

theorem invert_reduced (x : Value) (h : reduced x) : reduced (invert x) := by
  rw [← encode_decode x h, invert_value]
  exact encoded_reduced _

structure Candidate (base : Addr) (origin current : CPU) : Prop extends
    LocalState base origin current 234 where
  scale : read (layout origin) current.mem (.work 1) = scaled (parameter origin)
  value : read (layout origin) current.mem (.work 3) = firstX (denominator (scaled (parameter origin)))

theorem skip_regular (c : Invocation base) (h : LocalState base c.cpu s 166) :
    Path c.cpu s [[Access.fetch (base + 166#64) 2]] (s.advance 68) ∧
      LocalState base c.cpu (s.advance 68) 234 := by
  have path := jump_replay s h.cursor.pc (h.context.wrapper (c := c)) (h.context.executable (c := c))
  have pc : (s.advance 68).pc = base + BitVec.ofNat 64 234 := by
    change s.pc + 68#64 = _
    rw [h.cursor.pc, BitVec.add_assoc]
    rfl
  exact ⟨wrapper_path c path h.context,h.advance (c := c)
    ⟨pc,h.cursor.stack,h.cursor.outputPointer,h.cursor.inputPointer,h.cursor.table⟩
    (fun _ => rfl) (fun _ _ h => h) (fun _ _ => rfl)⟩

theorem timesA_ready (c : Invocation base) (d : Decision base c.cpu s) (zero : special c.cpu = true) :
    MulReady base c.cpu s .timesA := by
  have l := d.toLocalState
  rw [zero] at l
  refine ⟨l, ?_, ?_⟩
  · rw [Times.lhs, coefficient_read c d.context]; exact encoded_reduced Z
  · rw [Times.rhs, coefficient_read c d.context]; exact encoded_reduced Aprime

theorem invZA_ready (c : Invocation base)
    (x : Wrote base c.cpu s t .timesA 7 (Times.timesA.result c.cpu s)) :
    InverseReady base c.cpu t .invZA := by
  refine ⟨x.toLocalState, ?_⟩
  rw [Inversion.lhs, x.value]
  exact product_reduced _ _

theorem exceptionX_ready (c : Invocation base)
    (x : Wrote base c.cpu s t .timesA 7 (Times.timesA.result c.cpu s))
    (y : Wrote base c.cpu t u .invZA 8 (Inversion.invZA.result c.cpu t)) :
    MulReady base c.cpu u .exceptionX := by
  refine ⟨y.toLocalState, ?_, ?_⟩
  · rw [Times.lhs, coefficient_read c y.context]; exact encoded_reduced Bprime
  · rw [Times.rhs, y.value]
    exact invert_reduced _ (invZA_ready c x).canonical

theorem after_exception (c : Invocation base) (d : Decision base c.cpu s) (zero : special c.cpu = true)
    (x : Wrote base c.cpu s t .timesA 7 (Times.timesA.result c.cpu s))
    (y : Wrote base c.cpu t u .invZA 8 (Inversion.invZA.result c.cpu t))
    (z : Wrote base c.cpu u v .exceptionX 3 (Times.exceptionX.result c.cpu u)) :
    Candidate base c.cpu (v.advance 68) := by
  refine ⟨(skip_regular c z.toLocalState).2, ?_, ?_⟩
  · exact (z.other c (.work 1) (by decide)).trans ((y.other c (.work 1) (by decide)).trans
      ((x.other c (.work 1) (by decide)).trans d.scale))
  · have val := z.value
    rw [Times.result, Times.lhs, Times.rhs, coefficient_read c y.context, y.value, Inversion.result,
      Inversion.lhs, x.value, Times.result, Times.lhs, Times.rhs, coefficient_read c d.context,
      coefficient_read c d.context] at val
    unfold special at zero
    rw [firstX, if_pos zero]
    exact val

def mulBound := 6 + BlsFp2MulStandard.RISCV64.traceCount
def inverseBound := 6 + BlsFp2Inverse.RISCV64.instructionBound
def exceptionalBound := mulBound + inverseBound + mulBound + 1

theorem paired_exception (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (da : Decision base a.cpu s) (db : Decision base b.cpu t)
    (za : special a.cpu = true) (zb : special b.cpu = true) :
    ∃ ev sa sb, ev.length ≤ exceptionalBound ∧
      Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
      Candidate base a.cpu sa ∧ Candidate base b.cpu sb := by
  obtain ⟨_,_,_,n1,pa,pb,xa,xb⟩ := paired_mul a b same (timesA_ready a da za) (timesA_ready b db zb)
  obtain ⟨_,_,_,n2,qa,qb,ya,yb⟩ := paired_inverse a b same (invZA_ready a xa) (invZA_ready b xb)
  obtain ⟨_,_,_,n3,ra,rb,va,vb⟩ := paired_mul a b same (exceptionX_ready a xa ya) (exceptionX_ready b xb yb)
  have ua := (skip_regular a va.toLocalState).1
  have ub := (skip_regular b vb.toLocalState).1
  refine ⟨_,_,_,?_,((pa.append qa).append ra).append ua, ((pb.append qb).append rb).append ub,
    after_exception a da za xa ya va, after_exception b db zb xb yb vb⟩
  simp only [List.length_append]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add n1 n2) n3) 1

#print axioms invert_reduced
#print axioms skip_regular
#print axioms timesA_ready
#print axioms invZA_ready
#print axioms exceptionX_ready
#print axioms after_exception
#print axioms paired_exception

end Crypto.BlsSimpleSwu.RISCV64
