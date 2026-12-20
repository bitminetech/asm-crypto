import Proofs.BlsFastAggregateVerifyCached.X86Selected
import Proofs.BlsFastAggregateVerifyCached.Local

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open Crypto.BlsPairingCheck (outside_store keep_word)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.HMACSHA256 (stackRegion_slice regionSlice)

def passed (a : Cpu) : Region := ⟨a.regs.get .rsp + 8#64,8⟩

def staging (s : Cpu) :=
  (byteView (spills s)).write64 (s.regs.get .rsp+304) (outputPtr s)

variable (p : Entry l msg dst base fast auth a)

include p in
theorem Entry.spilled : Local (stack a) 312 (memory (checked a)) (byteView (spills (checked a))) := by
  rw [spills,byteView_write64,byteView_write64,p.checked_stack]
  have h : 312 ≤ (stack a).own := by change 312 ≤ 376;decide
  exact ((Local.refl (stack a) 312 (memory (checked a))).put (off := 288) p.inputs h
    (by decide) _).put (off := 296) p.inputs h (by decide) _

include p in
theorem Entry.arg_output (valid : (passed a).Valid) : outputPtr (checked a) = l.output := by
  have pos : (checked a).regs.get .rsp+384 = a.regs.get .rsp+8#64 := by
    rw [p.checked_stack]
    change a.regs.get .rsp - 376#64 + 384#64 = _
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,show -376#64 + 384#64 = 8#64 by decide]
  have f := p.frame_checked.trans (p.spilled.frame (by change 312 ≤ 376;decide) p.inputs.room)
  rw [outputPtr,byteView_read64,pos,← p.regs.output,byteView_read64]
  exact keep_word (fun z x => f.outside z (fun y => p.argumentApart z ⟨y,x⟩)) valid

include p in
theorem Entry.staged : Local (stack a) 312 (memory (checked a)) (staging (checked a)) := by
  rw [staging,p.checked_stack]
  exact p.spilled.put (off := 304) p.inputs (by change 312 ≤ 376;decide) (by decide) _

include p in
theorem Entry.before_clear : Frame (stack a) (memory a) (staging (checked a)) :=
  p.frame_checked.trans (p.staged.frame (by change 312 ≤ 376;decide) p.inputs.room)

include p in
theorem Entry.stage_saved :
    Unchanged (memory (start a)) (staging (checked a)) (stackRegion (a.regs.get .rsp) 48) := by
  have h : regionSlice (stack a).localFrame 328 48 = stackRegion (a.regs.get .rsp) 48 := by
    change regionSlice (stackRegion (a.regs.get .rsp) 376) 328 48 = _
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  rw [← h]
  have e : memory (checked a) = memory (start a) := by unfold checked; rfl
  rw [← e]
  exact p.staged.saved p.inputs (by change 328 + 48 ≤ 376;decide) (by decide)

theorem chosen_memory (s : Cpu) : memory (chosen s) = (staging s).write64 (outputPtr s) 0 := by
  change byteView (cleared s) = _
  rw [cleared,byteView_write64,byteView_write64]
  rfl

include p in
theorem Entry.cleared (valid : (passed a).Valid) :
    memory (chosen (checked a)) = (staging (checked a)).write64 l.output 0 := by
  rw [chosen_memory,p.arg_output valid]

include p in
theorem Entry.choose_effect (valid : (passed a).Valid) :
    Effect l (stack a) (memory a) (memory (chosen (checked a))) := by
  rw [p.cleared valid]
  exact (p.before_clear.effect l).trans (p.inputs.clear _)

include p in
theorem Entry.choose_saved (valid : (passed a).Valid) :
    Unchanged (memory (start a)) (memory (chosen (checked a))) (stackRegion (a.regs.get .rsp) 48) := by
  rw [p.cleared valid]
  intro z hit
  exact (outside_store _ _ p.inputs.valid.output z (fun y =>
    p.inputs.out z ⟨spill_full p.inputs.room z hit,y⟩)).trans (p.stage_saved z hit)

include p in
theorem Entry.choose_table (valid : (passed a).Valid) {keys : KeyTable} {old : Cache}
    (e : l.table.Encoding keys old (memory a)) :
    l.table.Encoding keys old (memory (chosen (checked a))) := by
  rw [p.cleared valid]
  exact p.inputs.valid.clear_table (p.before_clear.preserved p.inputs e)

include p in
theorem Entry.choose_zero (valid : (passed a).Valid) (fit : l.fits) (empty : l.table.indices = []) :
    Answer l (stack a) (memory a) (memory (chosen (checked a))) 0 := by
  rw [p.cleared valid]
  exact p.before_clear.empty_result p.inputs fit empty

#print axioms Entry.spilled
#print axioms Entry.arg_output
#print axioms Entry.staged
#print axioms Entry.before_clear
#print axioms Entry.stage_saved
#print axioms chosen_memory
#print axioms Entry.cleared
#print axioms Entry.choose_effect
#print axioms Entry.choose_saved
#print axioms Entry.choose_table
#print axioms Entry.choose_zero

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
