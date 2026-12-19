import Proofs.KzgVerifyImpl.ScalarSlots

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.BlsMillerLoop (Stack)

def negBefore (late : Bool) : Phase := if late then .copy else .start
def negAfter (late : Bool) : Phase := if late then .negZ else .negY

theorem negAdvance {l : Layout} {k : Stack} {m n : Arm64.Memory} {arg : Input} {late : Bool}
    (s : Space l k) (h : Data l m arg (negBefore late))
    (result : Negated m n (l.scalarInput late) l.work) :
    Trail l k m n ∧ Data l n arg (negAfter late) := by
  have u := result.toScalarChange.update s s.layout.negSpace.2
  have value := (h.operands.scalarInput late).neg result.value
  refine ⟨u.toTrail,?_⟩
  cases late
  · exact AfterStart.advance h s u value
  · exact AfterCopy.advance h s u value

#print axioms negAdvance

end Crypto.Kzg.VerifyImpl
