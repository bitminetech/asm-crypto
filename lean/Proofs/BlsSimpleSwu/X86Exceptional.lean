import Proofs.BlsSimpleSwu.X86Decide
import Proofs.BlsSimpleSwu.X86BranchReplay
import Proofs.BlsSimpleSwu.X86Inverse

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp6Mul (Pair fromFp2 product product_reduced reduced toFp2)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

structure Inverting (fast : Bool) (base : Val) extends Initial fast base where
  skipTarget : X86.canonical (base + 427#64) = true
  inversions : ∀ op : Inversion,
    InvRoom fast (op.site.target fast base) authority (slots fast base op.site cpu)

theorem invert_reduced (x : Pair) (h : reduced x) : reduced (invert x) := by
  rw [← encode_decode x h, invert_value]
  exact encoded_reduced _

structure Candidate (base : Val) (origin current : Cpu) : Prop extends
    LocalState base origin current 427 where
  scale : value origin current (.work 1) = scaled (parameter origin)
  value : value origin current (.work 3) = firstX (denominator (scaled (parameter origin)))

theorem skip_regular (c : Inverting fast base) (h : LocalState base c.cpu s 280) :
    Path fast base c.authority s [(base + 280#64, ⟨.jmp (.rel 142),5⟩, [])] {s with rip := base + 427#64} ∧
      LocalState base c.cpu {s with rip := base + 427#64} 427 := by
  have path := jump_replay fast s h.cursor.pc h.cursor.live (h.loaded c.gate) c.gate.code c.skipTarget
  exact ⟨.wrapper path,h.unchanged_step rfl h.cursor.live rfl rfl rfl rfl rfl⟩

theorem timesA_ready (c : Inverting fast base) (d : Decision base c.cpu s) (zero : special c.cpu = true) :
    MulReady base c.cpu s .timesA := by
  have l := d.toLocalState
  rw [zero] at l
  refine ⟨l, ?_, ?_⟩
  · rw [Times.lhs, coefficient_read c.toInitial d.toLocalState]; exact encoded_reduced Z
  · rw [Times.rhs, coefficient_read c.toInitial d.toLocalState]; exact encoded_reduced Aprime

theorem invZA_ready (c : Inverting fast base)
    (x : Wrote base c.cpu s t .timesA 7 (Times.timesA.result c.cpu s)) :
    InverseReady base c.cpu t .invZA := by
  refine ⟨x.toLocalState, ?_⟩
  rw [Inversion.lhs, x.result]
  exact product_reduced _ _

theorem exceptionX_ready (c : Inverting fast base)
    (x : Wrote base c.cpu s t .timesA 7 (Times.timesA.result c.cpu s))
    (y : Wrote base c.cpu t u .invZA 8 (Inversion.invZA.result c.cpu t)) :
    MulReady base c.cpu u .exceptionX := by
  refine ⟨y.toLocalState, ?_, ?_⟩
  · rw [Times.lhs, coefficient_read c.toInitial y.toLocalState]; exact encoded_reduced Bprime
  · rw [Times.rhs, y.result]
    exact invert_reduced _ (invZA_ready c x).canonical

theorem after_exception (c : Inverting fast base) (d : Decision base c.cpu s) (zero : special c.cpu = true)
    (x : Wrote base c.cpu s t .timesA 7 (Times.timesA.result c.cpu s))
    (y : Wrote base c.cpu t u .invZA 8 (Inversion.invZA.result c.cpu t))
    (z : Wrote base c.cpu u v .exceptionX 3 (Times.exceptionX.result c.cpu u)) :
    Candidate base c.cpu {v with rip := base + 427#64} := by
  refine ⟨(skip_regular c z.toLocalState).2, ?_, ?_⟩
  · exact (Wrote.other c.gate.geometry z (.work 1) (by decide)).trans ((Wrote.other c.gate.geometry y (.work 1) (by decide)).trans
      ((Wrote.other c.gate.geometry x (.work 1) (by decide)).trans d.scale))
  · have val := z.result
    rw [Times.result, Times.lhs, Times.rhs, coefficient_read c.toInitial y.toLocalState, y.result, Inversion.result,
      Inversion.lhs, x.result, Times.result, Times.lhs, Times.rhs, coefficient_read c.toInitial d.toLocalState,
      coefficient_read c.toInitial d.toLocalState] at val
    unfold special at zero
    rw [firstX, if_pos zero]
    exact val

def mulBound (fast : Bool) := 4 + BlsFp2MulStandard.X86_64.traceCount fast
def inverseBound (fast : Bool) := 4 + BlsFp2Inverse.X86_64.instructionBound fast
def exceptionalBound (fast : Bool) := mulBound fast + inverseBound fast + mulBound fast + 1

theorem paired_exception (a b : Inverting fast base) (same : SamePublic a.cpu b.cpu)
    (da : Decision base a.cpu s) (db : Decision base b.cpu t)
    (za : special a.cpu = true) (zb : special b.cpu = true) :
    ∃ ev sa sb, ev.length ≤ exceptionalBound fast ∧
      Path fast base a.authority s ev sa ∧ Path fast base b.authority t ev sb ∧
      Candidate base a.cpu sa ∧ Candidate base b.cpu sb := by
  obtain ⟨_,_,_,n1,pa,pb,xa,xb⟩ := paired_mul a.gate b.gate same (a.products .timesA) (b.products .timesA) (timesA_ready a da za) (timesA_ready b db zb)
  obtain ⟨_,_,_,n2,qa,qb,ya,yb⟩ := paired_inverse a.gate b.gate same (a.inversions .invZA) (b.inversions .invZA) (invZA_ready a xa) (invZA_ready b xb)
  obtain ⟨_,_,_,n3,ra,rb,va,vb⟩ := paired_mul a.gate b.gate same (a.products .exceptionX) (b.products .exceptionX) (exceptionX_ready a xa ya) (exceptionX_ready b xb yb)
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

end Crypto.BlsSimpleSwu.X86_64
