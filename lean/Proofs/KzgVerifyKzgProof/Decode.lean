import Proofs.KzgVerifyKzgProof.Ready

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.HMACSHA256 (stackRegion)

def Phase.point (c : Phase) := c = .commitment ∨ c = .proof
def Phase.scalar (c : Phase) := c = .z ∨ c = .y
def Phase.encoded (c : Phase) (v : Input) := if c = .commitment then v.commitment else v.proof
def Phase.fieldBytes (c : Phase) (v : Input) := if c = .z then v.z else v.y

variable {l : Layout} {v : Input} {m n : Arm64.Memory} {k : Stack} {d : Nat} {c : Phase} {r : Address}

theorem Phase.kind (h : c ≠ .verify) : c.point ∨ c.scalar := by
  cases c <;> simp_all [point,scalar]

theorem Phase.input_point (q : c.point) (data : Data l v m) :
    (readWords m (l.source c.source).base).bytes = c.encoded v := by
  rcases q with rfl | rfl
  · exact data.commitment
  · exact data.proof

theorem Phase.point_result (q : c.point)
    (p : PointResult (c.encoded v) (l.worker.ptr c.slot) m r) : Parsed l v m r c := by
  rcases q with rfl | rfl <;> exact p

theorem Phase.scalar_result (q : c.scalar)
    (p : ScalarResult (c.fieldBytes v) (l.worker.ptr c.slot) m r) : Parsed l v m r c := by
  rcases q with rfl | rfl <;> exact p

theorem Space.child_slot (p : Space l v k) (room : required ≤ v.capacity) (fit : d ≤ k.depth) (i : Phase) :
    (stackRegion k.child d).Disjoint (l.worker.slot i.slot) :=
  fun x hit => (p.outer room).saved i.slot x ⟨Stack.child_in p.room fit x hit.1,hit.2⟩

theorem Ready.decode (p : Space l v k) (room : required ≤ v.capacity)
    (before : Ready l v m c) (run : Child k d (l.worker.slot c.slot) m n) :
    Trail l v k m n ∧ Ready l v n c := by
  obtain ⟨trail,update⟩ := Trail.decode p room run
  exact ⟨trail,before.keep (p.valid.worker room) update⟩

#print axioms Phase.kind
#print axioms Phase.input_point
#print axioms Phase.point_result
#print axioms Phase.scalar_result
#print axioms Space.child_slot
#print axioms Ready.decode

end Crypto.Kzg.VerifyKzgProof
