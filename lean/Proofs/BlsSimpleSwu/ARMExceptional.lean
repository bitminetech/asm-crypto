import Proofs.BlsSimpleSwu.ARMDecide
import Proofs.BlsSimpleSwu.ARMInverse

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution PureOperation Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp6Mul (fromFp2 product product_reduced reduced toFp2)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)

variable {base : Address} {s t u v : State}

theorem invert_reduced (x : Value) (h : reduced x) : reduced (invert x) := by
  rw [← encode_decode x h, invert_value]
  exact encoded_reduced _

structure Candidate (base : Address) (origin current : State) : Prop extends
    LocalState base origin current 328 where
  scale : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)
  value : read (layout base origin) current.mem (.work 3) = firstX (denominator (scaled (parameter origin)))

private theorem jump_pure : PureOperation jump where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rfl
  projects := by intro s; cases s; rfl
  keepsPlatform := by intro s; cases s; rfl

def jumpEvents (base sp : Address) : List InstructionObservation :=
  [⟨base + 232, base + 328, sp, sp, []⟩]

theorem skip_regular (c : Invocation base) (h : LocalState base c.cpu s 232) :
    LinkedExecution (imageAt base) s (jumpEvents base (workingStack c.cpu)) (execute jump s) ∧
      LocalState base c.cpu (execute jump s) 328 := by
  let out := execute jump s
  have effect : out = s.setPC (s.pc + 96) := rfl
  have live : out.status = .Running := h.cursor.live
  have path := wrapper_step (Operation.pure jump_pure) h.cursor.pc (by decide) jump_checked
    (h.context.loaded .wrapper) h.cursor.live live
  have pc : out.pc = base + BitVec.ofNat 64 328 := by
    rw [effect]
    change s.pc + 96 = _
    rw [h.cursor.pc, BitVec.add_assoc]
    rfl
  have events : [instructionObservation jump s] = jumpEvents base (workingStack c.cpu) := by
    change ([⟨s.pc, out.pc, s.sp, out.sp, []⟩] : List InstructionObservation) = _
    have stack : out.sp = s.sp := rfl
    rw [pc, stack, h.cursor.pc, h.cursor.stack]
    rfl
  exact ⟨events ▸ path, ⟨pc, h.cursor.stack, h.cursor.outputPointer, h.cursor.inputPointer,
    h.cursor.table, live⟩, h.context.advance path (fun _ _ => rfl) (fun _ _ => rfl), h.saved, h.frame⟩

theorem timesA_ready (c : Invocation base) (d : Decision base c.cpu s) (zero : special c.cpu = true) :
    MulReady base c.cpu s .timesA := by
  have l := d.toLocalState
  rw [zero] at l
  refine ⟨l, ?_, ?_⟩
  · rw [Times.lhs, coefficient_read c d.context]; exact encoded_reduced Z
  · rw [Times.rhs, coefficient_read c d.context]; exact encoded_reduced Aprime

theorem invZA_ready (c : Invocation base)
    (x : Wrote base c.cpu s t .timesA 7 (Times.timesA.result base c.cpu s)) :
    InverseReady base c.cpu t .invZA := by
  refine ⟨x.toLocalState, ?_⟩
  rw [Inversion.lhs, x.value]
  exact product_reduced _ _

theorem exceptionX_ready (c : Invocation base)
    (x : Wrote base c.cpu s t .timesA 7 (Times.timesA.result base c.cpu s))
    (y : Wrote base c.cpu t u .invZA 8 (Inversion.invZA.result base c.cpu t)) :
    MulReady base c.cpu u .exceptionX := by
  refine ⟨y.toLocalState, ?_, ?_⟩
  · rw [Times.lhs, coefficient_read c y.context]; exact encoded_reduced Bprime
  · rw [Times.rhs, y.value]
    exact invert_reduced _ (invZA_ready c x).canonical

theorem after_exception (c : Invocation base) (d : Decision base c.cpu s) (zero : special c.cpu = true)
    (x : Wrote base c.cpu s t .timesA 7 (Times.timesA.result base c.cpu s))
    (y : Wrote base c.cpu t u .invZA 8 (Inversion.invZA.result base c.cpu t))
    (z : Wrote base c.cpu u v .exceptionX 3 (Times.exceptionX.result base c.cpu u)) :
    Candidate base c.cpu (execute jump v) := by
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

def mulBound := 4 + BlsFp2MulStandard.ARM64.code.length
def inverseBound := 3 + BlsFp2Inverse.ARM64.instructionBound
def exceptionalBound := mulBound + inverseBound + mulBound + 1

theorem paired_exception (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (da : Decision base a.cpu s) (db : Decision base b.cpu t)
    (za : special a.cpu = true) (zb : special b.cpu = true) :
    ∃ sa sb ev, ev.length ≤ exceptionalBound ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Candidate base a.cpu sa ∧ Candidate base b.cpu sb := by
  obtain ⟨_,_,_,n1,pa,pb,xa,xb⟩ := paired_mul a b same (timesA_ready a da za) (timesA_ready b db zb)
  obtain ⟨_,_,_,n2,qa,qb,ya,yb⟩ := paired_inverse a b same (invZA_ready a xa) (invZA_ready b xb)
  obtain ⟨_,_,_,n3,ra,rb,va,vb⟩ := paired_mul a b same (exceptionX_ready a xa ya) (exceptionX_ready b xb yb)
  have ua := (skip_regular a va.toLocalState).1
  have ub := (skip_regular b vb.toLocalState).1
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  rw [← work] at ub
  refine ⟨_,_,_,?_,((pa.append qa).append ra).append ua, ((pb.append qb).append rb).append ub,
    after_exception a da za xa ya va, after_exception b db zb xb yb vb⟩
  simp only [List.length_append, n1, n3]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left n2 _) _) _

#print axioms invert_reduced
#print axioms skip_regular
#print axioms timesA_ready
#print axioms invZA_ready
#print axioms exceptionX_ready
#print axioms after_exception
#print axioms paired_exception

end Crypto.BlsSimpleSwu.ARM64
