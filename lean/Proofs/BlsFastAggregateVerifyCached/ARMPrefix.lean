import Proofs.BlsFastAggregateVerifyCached.ARMSelected
import Proofs.BlsFastAggregateVerifyCached.Local

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open Crypto.BlsPairingCheck (outside_store keep_word)
open Crypto.HMACSHA256 (stackRegion)

def staging (s : State) := memory s

variable (p : Entry l msg dst base a)

include p in
theorem Entry.before_clear : Frame (stack a) (memory a) (staging (checked a)) := p.frame_checked

theorem stage_saved (a : State) :
    Unchanged (memory (start a)) (staging (checked a)) (stackRegion (a.sp) 96) := by
  unfold staging checked
  rw [after_memory]
  exact fun _ _ => rfl

theorem chosen_memory (s : State) : memory (chosen s) =
    (staging s).write64 (s.readReg64 .x6) 0 := rfl

include p in
theorem Entry.cleared :
    memory (chosen (checked a)) = (staging (checked a)).write64 l.output 0 := by
  rw [chosen_memory,p.arg_output]

include p in
theorem Entry.choose_effect :
    Effect l (stack a) (memory a) (memory (chosen (checked a))) := by
  rw [p.cleared]
  exact (p.before_clear.effect l).trans (p.inputs.clear _)

include p in
theorem Entry.choose_saved :
    Unchanged (memory (start a)) (memory (chosen (checked a))) (stackRegion (a.sp) 96) := by
  rw [p.cleared]
  intro z hit
  exact (outside_store _ _ p.inputs.valid.output z (fun y =>
    p.inputs.out z ⟨spill_full p.inputs.room z hit,y⟩)).trans (stage_saved a z hit)

include p in
theorem Entry.choose_table {keys : KeyTable} {old : Cache}
    (e : l.table.Encoding keys old (memory a)) :
    l.table.Encoding keys old (memory (chosen (checked a))) := by
  rw [p.cleared]
  exact p.inputs.valid.clear_table (p.before_clear.preserved p.inputs e)

include p in
theorem Entry.choose_zero (fit : l.fits) (empty : l.table.indices = []) :
    Answer l (stack a) (memory a) (memory (chosen (checked a))) 0 := by
  rw [p.cleared]
  exact p.before_clear.empty_result p.inputs fit empty

#print axioms Entry.before_clear
#print axioms stage_saved
#print axioms chosen_memory
#print axioms Entry.cleared
#print axioms Entry.choose_effect
#print axioms Entry.choose_saved
#print axioms Entry.choose_table
#print axioms Entry.choose_zero

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
