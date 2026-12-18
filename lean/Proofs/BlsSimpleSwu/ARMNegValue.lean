import Proofs.BlsSimpleSwu.ARMNegAdmission

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced)
open EthLib.Base.ByteOrder (toLE ofLE toLE_ofLE)

theorem bytes_element (x : BlsFp2Add.Coefficients) : x.bytes = element x.values := by
  simp only [element, BlsFp2Add.Coefficients.bytes, BlsFp2Add.Coefficients.values,
    ← BlsFpNeg.ofLE_words, toLE_ofLE]

theorem values_element (x : BlsFp2Add.Coefficients) {y : Value} (h : reduced y)
    (eq : x.bytes = element y) : x.values = y := by
  have r := congrArg (fun a : BlsFp2Add.Element => (ofLE a.c0, ofLE a.c1)) eq
  change (ofLE x.bytes.c0, ofLE x.bytes.c1) = (ofLE (element y).c0, ofLE (element y).c1) at r
  rw [element_bytes y h] at r
  simp only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] at r
  exact r

theorem negate_reduced (x : Value) : reduced (negate x) :=
  ⟨BlsFpNeg.reference_canonical _, BlsFpNeg.reference_canonical _⟩

def Negation.result (op : Negation) (base : Address) (origin current : State) :=
  negate (read (layout base origin) current.mem op.source)

structure NegResult (base : Address) (origin before after : State) (op : Negation) : Prop extends
    ChildExit op.site before after where
  value : (readFp2 after.mem (op.dest base origin).base).values = op.result base origin before
  keep : ∀ p, ¬(op.dest base origin).Contains p →
    after.mem.cells p = (entered op.site before).mem.cells p

variable {base : Address} {s t : State}

theorem negB_write (c : Invocation base) (h : LocalState base c.cpu s 236)
    {ev : List Crypto.ARM64.Imported.InstructionObservation}
    (path : Crypto.ARM64.Linked.LinkedExecution (imageAt base) (entered .negB s) ev t)
    (result : NegResult base c.cpu s t .constantB) :
    Wrote base c.cpu s t .negB 4 (Negation.constantB.result base c.cpu s) :=
  LocalState.write c h result.toChildExit path result.value (fun p _ away => result.keep p away)

#print axioms bytes_element
#print axioms values_element
#print axioms negate_reduced
#print axioms negB_write

end Crypto.BlsSimpleSwu.ARM64
