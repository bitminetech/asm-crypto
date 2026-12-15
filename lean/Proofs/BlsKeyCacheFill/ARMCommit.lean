import Proofs.BlsKeyCacheFill.Temporary
import Proofs.BlsKeyCacheFill.ARMTag

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.BlsFp12Conjugate (copyWords)
variable {f : Stack}

open Crypto.HMACSHA256.ARM64 (writeWords_canWrite)

def afterBranch (s : State) := runDecoded branch s
def beforeKey (s : State) :=
  if s.readReg64 .x0 = 0#64 then runDecoded copyPoint (afterBranch s) else afterBranch s
def commit (s : State) := runDecoded storeEntry (beforeKey s)

structure Access (r : Request) (i : Nat) (f : Stack) (m : Arm64.Memory) : Prop where
  tag : m.canWrite (r.slot i).base 8 = true
  key : CopyAccess m ((r.slot i).base+8#64) (r.input i).base 6
  point : CopyAccess m ((r.slot i).base+56#64) f.low 12

theorem commit_effect (room : Space r i f) (a : InSlot r i s) (sp : s.sp = f.low)
    (access : Access r i f s.mem) :
    Steady s (commit s) ∧ (commit s).mem = writeKeyLast r i s.mem f.low (s.readReg64 .x0) ∧
      (commit s).pc = s.pc+104#64 := by
  obtain ⟨h,m,p,c⟩ := checked_branch s
  have z := a.keep h
  have temp := h.stack.trans sp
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

theorem commit_updated (room : Space r i f) (a : InSlot r i s) (sp : s.sp = f.low) (access : Access r i f s.mem)
    (status : s.readReg64 .x0 = BlsKeyValidatePoint.status (r.keyAt s.mem i))
    (miss : ¬(r.entryAt s.mem i).hit (r.keyAt s.mem i))
    (point : PointResult r i s.mem f.low) :
    Steady s (commit s) ∧ Updated r f.area i s.mem (commit s).mem ∧
      (commit s).pc = s.pc+104#64 := by
  obtain ⟨h,m,p⟩ := commit_effect room a sp access
  refine ⟨h,?_,p⟩
  rw [m,status]
  exact write_last_updated room.valid room.active miss point

end Crypto.BlsKeyCacheFill.ARM64
