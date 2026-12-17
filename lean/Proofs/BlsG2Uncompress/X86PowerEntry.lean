import Proofs.BlsG2Uncompress.X86CurveFrame
import Proofs.BlsG1Uncompress.X86FamilySum

set_option maxRecDepth 25000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.X86_64.Linked (sumFamily)
open Crypto.BlsFp2SquareStandard.X86_64 (ImageId)

abbrev PowerImage (fast : Bool) := (Unit ⊕ ParserImage fast) ⊕ ImageId ⊕ ImageId

def powerFamily (fast : Bool) (base : Val) : Family (PowerImage fast) :=
  sumFamily (sumFamily (profileWrapperFamily fast base) (parserFamily fast (parserAddress fast base)))
    (sumFamily (Crypto.BlsFp2SquareStandard.X86_64.family fast (CallSite.square.target fast base))
      (Crypto.BlsFp2MulStandard.X86_64.family fast (CallSite.cube.target fast base)))

theorem wrapper_power (path : LinkedReplay (profileWrapperFamily fast base) ra s ev t) :
    LinkedReplay (powerFamily fast base) ra s ev t := (path.sumLeft _).sumLeft _

theorem ParsingPath.power (path : ParsingPath fast base ra s ev t) :
    LinkedReplay (powerFamily fast base) ra s ev t := by
  induction path with
  | wrapper h => exact wrapper_power h
  | parse h => exact (h.sumRight _).sumLeft _
  | append _ _ p q => exact p.append q

structure PowerRoom (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) : Prop where
  square : SquareRoom fast ra (callSlots fast base .square a)
  mul : MulRoom fast ra (callSlots fast base .cube a)
  squareCall : CallAccess fast base .square ra a
  mulCall : CallAccess fast base .cube ra a
  bounds : WorkBounds a
  lower : 320 ≤ (a.regs.get .rsp).toNat

structure PowerStep (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) (ev : List Event)
    (s : Cpu) (x : Element) (site : CallSite) : Prop where
  path : LinkedReplay (powerFamily fast base) ra a ev s
  next : Reached fast base site.start ra a s
  value : coord a s 0 = x

theorem PowerStep.start (p : ParsingPath fast base ra a ev s) (room : ParseInputs fast base ra a)
    (h : SquareInput base a s x) : PowerStep fast base ra a ev s x .square :=
  ⟨p.power, ⟨h.at_square, p.preserves, room.kept p⟩, by rw [coord_zero]; exact h.value⟩

theorem Invoke.square_resources (h : Invoke fast base .square ra a s ev t)
    (room : PowerRoom fast base ra a) (value : coord a s 0 = x) (valid : BlsG2Neg.ValidCoordinate x) :
    ∃ c : Crypto.BlsFp2SquareStandard.X86_64.Resources fast (CallSite.square.target fast base),
      c.authority = ra ∧ c.cpu = t := by
  apply room.square.enter h.child.slots h.child.step.live h.kept _ h.link
  change (readFp2 (byteView t.mem) (t.regs.get .rdi)).canonical
  apply coeffs_valid _ valid
  simp only [h.child.step.first, CallSite.first, h.child.before.stack, h.child.readX]
  rw [coord_zero] at value
  exact value

theorem Invoke.mul_resources (h : Invoke fast base .cube ra a s ev t)
    (room : PowerRoom fast base ra a) (value : coord a s 0 = x) (valid : BlsG2Neg.ValidCoordinate x)
    (sq : coord a s 192 = squared x) :
    ∃ c : Crypto.BlsFp2MulStandard.X86_64.Resources fast (CallSite.cube.target fast base),
      c.authority = ra ∧ c.cpu = t := by
  apply room.mul.enter h.child.slots (h.child.third (.inl rfl)) h.child.step.live h.kept _ _ h.link
  · change (readFp2 (byteView t.mem) (t.regs.get .rdi)).canonical
    apply coeffs_valid _ (squared_valid x)
    simp only [h.child.step.first, CallSite.first, h.child.before.stack]
    exact (h.child.coord_eq 192 (by decide)).trans sq
  · change (readFp2 (byteView t.mem) (t.regs.get .rsi)).canonical
    apply coeffs_valid _ valid
    simp only [h.child.step.second, CallSite.second, h.child.before.stack, h.child.readX]
    rw [coord_zero] at value
    exact value

theorem AtChild.square_public (p : AtChild fast base .square a s u) (q : AtChild fast base .square b t v)
    (same : a.regs.get .rsp = b.regs.get .rsp) : Crypto.BlsFp2SquareStandard.X86_64.SamePublic u v := by
  refine ⟨p.step.pc.trans q.step.pc.symm, ?_, ?_, ?_, p.step.link.trans q.step.link.symm⟩
  all_goals simp only [p.step.stack, q.step.stack, p.step.first, q.step.first, p.step.second, q.step.second,
    CallSite.first, CallSite.second, p.before.stack, q.before.stack, same]

theorem AtChild.mul_public (p : AtChild fast base .cube a s u) (q : AtChild fast base .cube b t v)
    (same : a.regs.get .rsp = b.regs.get .rsp) : Crypto.BlsFp2MulStandard.X86_64.SamePublic u v := by
  refine ⟨p.step.pc.trans q.step.pc.symm, ?_, ?_, ?_, ?_, p.step.link.trans q.step.link.symm⟩
  all_goals simp only [p.step.stack, q.step.stack, p.step.first, q.step.first, p.step.second, q.step.second,
    p.step.third, q.step.third, CallSite.first, CallSite.second, CallSite.third, p.before.stack, q.before.stack, same]

#print axioms wrapper_power
#print axioms ParsingPath.power
#print axioms PowerStep.start
#print axioms Invoke.square_resources
#print axioms Invoke.mul_resources
#print axioms AtChild.square_public
#print axioms AtChild.mul_public

end Crypto.BlsG2Uncompress.X86_64
