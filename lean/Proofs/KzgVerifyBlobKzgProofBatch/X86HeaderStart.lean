import Proofs.KzgVerifyBlobKzgProofBatch.X86HeaderState

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.Poly1305.X86_64 (execute_append)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

def log (s : Cpu) := eventsFor ops s

structure Start (p : Placement) (base : Address) (adx : Bool) (a : Crypto.Baseline.Authority) (s : Cpu) (r : Region) (n : Nat) : Prop
    extends Entry s r n where
  profile : p ∈ Calls.profiles adx
  pc : s.rip = base + 438#64
  image : loaded (Calls.bytes adx p) base s
  text : CodeAuthority (Calls.bytes adx p) base a
  grants : Crypto.Kzg.CellChallenge.X86_64.Ready a s ops

variable {p : Placement} {base : Address} {adx : Bool} {a : Crypto.Baseline.Authority} {s t : Cpu}
    {r : Region} {n cap : Nat} {v : Input} {batch : Batch}

theorem Entry.begin_loop (h : Entry s r v.blobs.size) (ready : Ready r v.capacity v.blobs.size)
    (rows : Rows v r (byteView s.mem) v.blobs.size batch) :
    Transcript.Progress v r (byteView (out s).mem) batch 0 := by
  have start := Transcript.begin_loop ready rows
  refine start.keep ready ?_
  intro q hit
  rw [(h.result ready).2.2.2.2]
  exact (BlsPairingCheck.outside_store _ _ (h.slot 80#64 (by simp)) q
    (fun bad => h.away 80#64 (by simp) q ⟨bad,hit⟩)).trans
    (BlsPairingCheck.outside_store _ _ (h.slot 88#64 (by simp)) q
      (fun bad => h.away 88#64 (by simp) q ⟨bad,hit⟩))

theorem Start.run (h : Start p base adx a s r n) :
    LinkedReplay (Block.family (Calls.bytes adx p) base) a s (log s) (out s) := by
  obtain ⟨_,path,_,eq⟩ := Block.replay_sequence (linked adx h.profile) h.pc h.text h.image h.grants
  rw [eq] at path
  rw [← decoded]
  exact path

theorem log_length (s : Cpu) : (log s).length = 19 := by rfl

#print axioms Entry.begin_loop
#print axioms Start.run
#print axioms log_length
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
