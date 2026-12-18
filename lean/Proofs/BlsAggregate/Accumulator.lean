import Proofs.BlsAggregate.Preservation

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 2200000

namespace Crypto.BlsAggregate
open Arm64 (Memory)
open EthLib.Cryptography.Bls (BLSSignature G1 G2 BlsError)
open EthLib.Cryptography.Bls.Signatures (pointToSignature)
open Crypto.BlsG2Double (pointValue pointRegion readPoint)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Uncompress (encodePoint)

def side : Nat → Bool
  | 0 => false
  | i+1 => !(side i)

structure Accumulator (f : Stack) (saved : Memory) (i : Nat) (p : G2) (m : Memory) : Prop where
  stable : Preserves f saved m
  value : Holds m (f.address (side i)) p

structure Parsed (f : Stack) (saved : Memory) (i : Nat) (p : G2) (k : BLSSignature)
    (m : Memory) (result : BitVec 64) : Prop where
  acc : Accumulator f saved i p m
  status : result = BlsG2Uncompress.status k
  output : ∀ q, BlsG2Uncompress.reference k = some q → readPoint m (f.low + 288#64) = q

structure Operands (f : Stack) (saved : Memory) (i : Nat) (p q : G2) (m : Memory) : Prop where
  acc : Accumulator f saved i p m
  next : Holds m (f.low + 288#64) q

variable {f : Stack} {saved m n : Memory} {i : Nat} {p q : G2} {k : BLSSignature} {code : BitVec 64}

theorem Accumulator.scratch (a : Accumulator f saved i p m) (g : f.Good)
    (frame : ∀ x, ¬f.callee.Contains x → n.cells x = m.cells x) :
    Accumulator f saved i p n := by
  obtain ⟨stable,work⟩ := Preserves.child g frame
  refine ⟨a.stable.trans stable,a.value.preserve (g.buffer_region _) ?_⟩
  intro x hit
  exact work x (g.buffer_inside (side i) x (by rw [Stack.buffer_eq];exact hit))

theorem Accumulator.parsed (a : Accumulator f saved i p m) (g : f.Good)
    (frame : ∀ x, ¬f.callee.Contains x → ¬f.point.Contains x → n.cells x = m.cells x)
    (status : code = BlsG2Uncompress.status k)
    (output : ∀ r, BlsG2Uncompress.reference k = some r → readPoint n (f.low + 288#64) = r) :
    Parsed f saved i p k n code := by
  obtain ⟨stable,value⟩ := Preserves.parse g a.value frame
  exact ⟨⟨a.stable.trans stable,value⟩,status,output⟩

theorem Parsed.reject (a : Parsed f saved i p k m code) {err : BlsError}
    (bad : G2.uncompress k = .error err) : code ≠ 0#64 := by
  rw [a.status,BlsG2Uncompress.status,invalid k err bad]
  decide

theorem Parsed.accept (a : Parsed f saved i p k m code)
    (ok : G2.uncompress k = .ok q) : code = 0#64 ∧ Operands f saved i p q m := by
  have valid := decoded k q ok
  refine ⟨?_,a.acc,holds_iff.mpr (a.output _ valid)⟩
  rw [a.status,BlsG2Uncompress.status,valid]
  rfl

theorem Operands.scratch (a : Operands f saved i p q m) (g : f.Good)
    (frame : ∀ x, ¬f.callee.Contains x → n.cells x = m.cells x) :
    Operands f saved i p q n := by
  obtain ⟨valid,inside⟩ := g.window 288 288 (by decide)
  exact ⟨a.acc.scratch g frame,a.next.preserve valid
    (fun x hit => frame x (fun c => g.callee_workspace x ⟨c,inside x hit⟩))⟩

theorem Operands.sum (a : Operands f saved i p q m) (g : f.Good)
    (frame : ∀ x, ¬f.callee.Contains x → ¬(f.buffer (!(side i))).Contains x → n.cells x = m.cells x)
    (result : pointValue n (f.address (!(side i))) = BlsG2Add.reference
      (readPoint m (f.address (side i))) (readPoint m (f.low + 288#64))) :
    Accumulator f saved (i+1) (G1.add p q) n :=
  ⟨a.acc.stable.trans (Preserves.add g _ frame),advance a.acc.value a.next result⟩

theorem Accumulator.signature (a : Accumulator f saved i p m) :
    BlsG2Compress.reference (readPoint m (f.address (side i))) = pointToSignature p :=
  compress a.value

#print axioms Accumulator.scratch
#print axioms Accumulator.parsed
#print axioms Parsed.reject
#print axioms Parsed.accept
#print axioms Operands.scratch
#print axioms Operands.sum
#print axioms Accumulator.signature

end Crypto.BlsAggregate
