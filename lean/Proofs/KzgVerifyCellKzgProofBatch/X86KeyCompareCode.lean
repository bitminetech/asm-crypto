import Proofs.KzgVerifyCellKzgProofBatch.X86Sequence
import Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompare

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 52000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
abbrev Path (c : Context) :=
  Crypto.X86_64.Linked.LinkedReplay (Native.family (Calls.bytes c.adx .verify) c.base) c.auth
open Native (checkSequence eventsFor replay_sequence)

def code := comparison ++ compareEnd

theorem linked (adx : Bool) : checkSequence (Calls.bytes adx .verify) 392 code = true := by
  cases adx <;> decide +kernel

theorem replay {c : Context} (s : Cpu)
    (pc : s.rip = c.base + 392#64)
    (image : Installed c s) (grants : Native.Rights c.auth s code) :
    Path c s (eventsFor code s) (execute code s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := 392) (ops := code)
    (linked c.adx) pc c.text image grants
  rwa [events] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
