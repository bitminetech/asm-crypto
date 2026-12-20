import Models.KzgVerifyBlobKzgProofBatchImage

set_option autoImplicit false
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

abbrev Call := Nat × String × Int
abbrev Placement := String × Int × Array UInt8

def delta (p : Placement) (c : Call) : Int :=
  if c.2.1 = "crypto_sha256" then p.2.1 else c.2.2

def target (p : Placement) (c : Call) (base : BitVec 64) := base + BitVec.ofInt 64 (delta p c)

def link (width : Nat) (c : Call) (base : BitVec 64) := base + BitVec.ofNat 64 (c.1 + width)

def checked (profiles : List Placement) (calls : List Call)
    (test : Placement → Call → Bool) : Bool :=
  profiles.all fun p => calls.all fun c => decide (c.1 < 2^64) && test p c

theorem extract {profiles : List Placement} {calls : List Call} {test : Placement → Call → Bool}
    {p : Placement} {c : Call} (all : checked profiles calls test = true)
    (placed : p ∈ profiles) (site : c ∈ calls) :
    c.1 < 2^64 ∧ test p c = true := by
  have here := List.all_eq_true.mp (List.all_eq_true.mp all p placed) c site
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using here

theorem destination (p : Placement) (c : Call) (base : BitVec 64) :
    base + BitVec.ofNat 64 c.1 + BitVec.ofInt 64 (delta p c - c.1) = target p c base := by
  unfold target
  rw [BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add]
  congr 2
  omega

#print axioms extract
#print axioms destination
end Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
