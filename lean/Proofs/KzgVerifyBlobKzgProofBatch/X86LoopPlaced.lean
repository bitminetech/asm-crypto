import Proofs.KzgVerifyBlobKzgProofBatch.X86Replay
import Proofs.KzgVerifyBlobKzgProofBatch.X86Shift

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)

theorem placed (adx : Bool) (l : Loop) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (x86Site l).offset (test l) = true ∧
    Block.checkSequence (Calls.bytes adx p) (x86Site l).backOffset (back l) = true := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (x86Site l).offset (test l) &&
      Block.checkSequence (Calls.bytes adx q) (x86Site l).backOffset (back l)) = true := by
    cases adx <;> cases l <;> decide +kernel
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ profile)

#print axioms placed

theorem placed_test (adx : Bool) (l : Loop) (base : Val) (s : Cpu) (rights : Authority)
    {p : Placement} (profile : p ∈ Calls.profiles adx)
    (pc : s.rip = base + BitVec.ofNat 64 (x86Site l).offset)
    (image : loaded (Calls.bytes adx p) base s)
    (entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base rights)
    (ready : Ready rights s (test l)) :
    LinkedReplay (Block.family (Calls.bytes adx p) base) rights s (eventsFor (test l) s) (execute (test l) s) := by
  obtain ⟨_,path,_,log⟩ := Block.replay_sequence (placed adx l profile).1 pc entry image ready
  rw [log] at path
  exact path

#print axioms placed_test

theorem placed_back (adx : Bool) (l : Loop) (base : Val) (s : Cpu) (rights : Authority)
    {p : Placement} (profile : p ∈ Calls.profiles adx)
    (pc : s.rip = base + BitVec.ofNat 64 (x86Site l).backOffset)
    (image : loaded (Calls.bytes adx p) base s)
    (entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base rights)
    (ready : Ready rights s (back l)) :
    LinkedReplay (Block.family (Calls.bytes adx p) base) rights s (eventsFor (back l) s) (execute (back l) s) := by
  obtain ⟨_,path,_,log⟩ := Block.replay_sequence (placed adx l profile).2 pc entry image ready
  rw [log] at path
  exact path

#print axioms placed_back

end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
