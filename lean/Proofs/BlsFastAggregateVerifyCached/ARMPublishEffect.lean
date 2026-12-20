import Proofs.BlsFastAggregateVerifyCached.ARMPublishTag
import Proofs.BlsFastAggregateVerifyCached.WriteRooms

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
open Crypto.BlsKeyCacheFill (Request writeKeyFirst writeKeyLast)
open Crypto.HMACSHA256.ARM64 (writeWords_canWrite)

variable {r : Request} {i : Nat} {f : Stack} {s t : State}

structure Located (r : Request) (i : Nat) (s : State) : Prop where
  entry : s.readReg64 .x28 = (r.slot i).base
  key : s.readReg64 .x27 = (r.input i).base

theorem Located.keep (w : Located r i s) (h : Steady s t) :
    Located r i t := ⟨h.entry.trans w.entry,h.key.trans w.key⟩

def afterBranch (s : State) := runDecoded branch s
def beforeKey (s : State) :=
  if s.readReg64 .x0 = 0#64 then runDecoded copyPoint (afterBranch s) else afterBranch s
def commit (s : State) := runDecoded storeEntry (beforeKey s)

structure Access (r : Request) (i : Nat) (f : Stack) (m : Arm64.Memory) : Prop where
  tag : m.canWrite (r.slot i).base 8 = true
  key : CopyAccess m ((r.slot i).base+8#64) (r.input i).base 6
  point : CopyAccess m ((r.slot i).base+56#64) (temporary f).base 12

theorem commit_effect (room : WriteRooms r i f) (a : Located r i s) (sp : s.sp = f.body)
    (access : Access r i f s.mem) :
    Steady s (commit s) ∧ (commit s).mem = writeKeyLast r i s.mem (temporary f).base (s.readReg64 .x0) ∧
      (commit s).pc = s.pc+104#64 := by
  obtain ⟨h,m,p,c⟩ := checked_branch s
  have z := a.keep h
  have temp : (runDecoded branch s).sp + 144#64 = (temporary f).base := by rw [h.stack,sp];rfl
  unfold commit beforeKey afterBranch writeKeyLast
  by_cases yes : s.readReg64 .x0 = 0#64
  · rw [if_pos yes,if_pos yes]
    rw [if_pos yes] at p
    obtain ⟨k,n,q,b⟩ := point_step (runDecoded branch s)
      (by rw [z.entry,temp];exact room.point) (by rw [z.entry,temp,m];exact access.point)
    have y := z.keep k
    rw [z.entry,temp,m] at n
    obtain ⟨j,l,d⟩ := key_step (runDecoded copyPoint (runDecoded branch s))
      (by rw [n,y.entry,copyWords,writeWords_canWrite];exact access.tag)
      (by rw [y.entry,y.key];exact room.key)
      (by rw [n,y.entry,y.key];exact (access.key.point _ _).tag _ _)
    refine ⟨(h.trans k).trans j,?_,?_⟩
    · rw [l,y.entry,y.key,b,n]
      rfl
    · rw [d,q,p,BitVec.add_assoc,BitVec.add_assoc];rfl
  · rw [if_neg yes,if_neg yes]
    rw [if_neg yes] at p
    obtain ⟨j,l,d⟩ := key_step (runDecoded branch s)
      (by rw [m,z.entry];exact access.tag)
      (by rw [z.entry,z.key];exact room.key)
      (by rw [m,z.entry,z.key];exact access.key.tag _ _)
    refine ⟨h.trans j,?_,?_⟩
    · rw [l,z.entry,z.key,c,m]
      rfl
    · rw [d,p,BitVec.add_assoc];rfl

#print axioms Located.keep
#print axioms commit_effect

end Crypto.BlsFastAggregateVerifyCached.ARM64.Publish
