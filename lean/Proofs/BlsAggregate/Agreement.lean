import Reference.BlsAggregate
import Reference.BlsG2Add
import Reference.BlsG2Compress
import Proofs.BlsG2Uncompress.Representation

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
namespace Crypto.BlsAggregate

open EthLib.Cryptography.Bls (BLSSignature BlsError G1 G2)
open EthLib.Cryptography.Bls.Signatures (aggregate pointToSignature)
open Crypto.BlsG2Uncompress (encodePoint decode_encode)
open Crypto.BlsG2Double (coordinates)

abbrev Sum := Except BlsError G2

def step (p : G2) (sig : BLSSignature) : Sum := do
  return G1.add p (← G2.uncompress sig)

def loop (p : G2) : Signatures → Sum
  | [] => .ok p
  | sig :: tail =>
    match G2.uncompress sig with
    | .error e => .error e
    | .ok q => loop (G1.add p q) tail

def finish (acc : Sum) : Result := do
  return pointToSignature (← acc)

theorem fold_loop (sigs : Signatures) (p : G2) :
    sigs.foldlM step p = loop p sigs := by
  induction sigs generalizing p with
  | nil => rfl
  | cons sig tail ih =>
    rw [List.foldlM_cons,loop]
    unfold step
    cases h : G2.uncompress sig with
    | error => rfl
    | ok q => exact ih (G1.add p q)

theorem reference_nil : reference [] = .error .emptySignatureList := rfl

theorem reference_cons (sig : BLSSignature) (tail : Signatures) :
    reference (sig::tail) = finish (loop G1.zero (sig::tail)) := by
  unfold reference aggregate
  simp only [List.isEmpty_toArray,List.isEmpty_cons,Bool.false_eq_true,if_false]
  rw [← Array.foldlM_toList,List.toList_toArray,← fold_loop]
  rfl

theorem status_nil : status [] = 9#64 := rfl

theorem status_cons (sig : BLSSignature) (tail : Signatures) :
    status (sig::tail) = if (loop G1.zero (sig::tail)).toOption.isSome then 0 else 8 := by
  rw [status,reference_cons]
  cases loop G1.zero (sig::tail) <;> rfl

theorem decoded (sig : BLSSignature) (p : G2) (ok : G2.uncompress sig = .ok p) :
    BlsG2Uncompress.reference sig = some (encodePoint p) := by
  rw [BlsG2Uncompress.reference,ok]
  rfl

theorem invalid (sig : BLSSignature) (e : BlsError) (err : G2.uncompress sig = .error e) :
    BlsG2Uncompress.reference sig = none := by
  rw [BlsG2Uncompress.reference,err]
  rfl

theorem addition (p q : G2) :
    BlsG2Add.reference (encodePoint p) (encodePoint q) = coordinates (G1.add p q) := by
  rw [BlsG2Add.reference,decode_encode,decode_encode]

theorem compression (p : G2) :
    BlsG2Compress.reference (encodePoint p) = pointToSignature p := by
  change G2.compress (BlsG2Double.decode (encodePoint p)) = _
  rw [decode_encode]
  rfl

#print axioms fold_loop
#print axioms reference_nil
#print axioms reference_cons
#print axioms status_nil
#print axioms status_cons
#print axioms decoded
#print axioms invalid
#print axioms addition
#print axioms compression

end Crypto.BlsAggregate
