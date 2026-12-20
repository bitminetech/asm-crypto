import Proofs.BlsFastAggregateVerifyCached.ARMPublishEvents

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Publish

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.ARM64 (copyPair pairSource pairTarget copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)


open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsKeyCacheFill (Request)
open Crypto.Baseline (Address)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses DataAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

variable {s : State} {base : Address} {r : Request} {i : Nat} {f : Stack}

def storeEvents (pc sp dst src result : Word) :=
  (two pc sp (pc + if result = 0#64 then 8#64 else 68#64) ++
    if result = 0#64 then pointWrite (pc+8#64) sp dst else []) ++
    keyWrite (pc+68#64) sp dst src

theorem store_events (room : WriteRooms r i f) (a : Located r i s) (sp : s.sp = f.body)
    (access : Access r i f s.mem) :
    commitTrace s = storeEvents s.pc f.body (r.slot i).base (r.input i).base (s.readReg64 .x0) := by
  obtain ⟨h,m,p,c⟩ := checked_branch s
  have z := a.keep h
  have temp := h.stack.trans sp
  rw [commitTrace,beforeKey,afterBranch,branch_events,p,sp,storeEvents]
  by_cases yes : s.readReg64 .x0 = 0#64
  · rw [if_pos yes] at p
    have b := (show Buffers ((runDecoded branch s).readReg64 .x28+56#64) ((runDecoded branch s).sp + 144#64) 12 by
      rw [z.entry,temp];exact room.point)
    have w := (show CopyAccess (runDecoded branch s).mem ((runDecoded branch s).readReg64 .x28+56#64)
        ((runDecoded branch s).sp + 144#64) 12 by rw [z.entry,temp,m];exact access.point)
    obtain ⟨k,n,q,_⟩ := point_step (runDecoded branch s) b w
    have y := z.keep k
    rw [z.entry,temp,m] at n
    simp only [if_pos yes]
    rw [point_write_events _ b w,key_write_events _
      (by rw [n,y.entry,copyWords,writeWords_canWrite];exact access.tag)
      (by rw [y.entry,y.key];exact room.key)
      (by rw [n,y.entry,y.key];exact (access.key.point _ _).tag _ _),
      y.entry,y.key,k.stack,q,z.entry,temp,p,BitVec.add_assoc]
    rfl
  · rw [if_neg yes] at p
    simp only [if_neg yes]
    rw [key_write_events _ (by rw [m,z.entry];exact access.tag)
      (by rw [z.entry,z.key];exact room.key)
      (by rw [m,z.entry,z.key];exact access.key.tag _ _),p,temp,z.entry,z.key]

theorem store_bound (s : State) : (commitTrace s).length ≤ 26 := by
  have count (ops : List Arm64.Instr) (t : State) : (decodedEvents ops t).length = ops.length := by
    induction ops generalizing t with
    | nil => rfl
    | cons _ _ ih => simp only [decodedEvents,List.length_cons,ih]
  unfold commitTrace
  split <;> simp only [List.length_append,List.length_nil,count] <;> decide +kernel

#print axioms store_events
#print axioms store_bound

end Crypto.BlsFastAggregateVerifyCached.ARM64.Publish
