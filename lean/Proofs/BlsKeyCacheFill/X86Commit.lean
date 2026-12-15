import Proofs.BlsKeyCacheFill.Temporary
import Proofs.BlsKeyCacheFill.X86Tag

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.BlsFp12Conjugate (copyWords)
variable {f : Stack}

def commit (s : Cpu) :=
  if s.regs.get .rax = 0#64 then taggedPoint (taggedKey s) else execute invalidEntry (taggedKey s)

theorem commit_effect (room : Space r i f) (a : InSlot r i s) (sp : s.regs.get .rsp = f.low)
    (live : s.ms = none) (bad : canonical (s.rip+288#64) = true) (done : canonical (s.rip+295#64) = true) :
    Steady s (commit s) ∧ (byteView (commit s).mem) = writeKeyFirst r i (byteView s.mem) f.low (s.regs.get .rax) ∧
      (commit s).rip = s.rip+295#64 := by
  obtain ⟨h,m,p⟩ := key_step s live bad (by rw [a.entry,a.key];exact room.key)
  rw [a.entry,a.key] at m
  have z := a.keep h
  have temp := h.stack.trans sp
  unfold commit writeKeyFirst
  by_cases yes : s.regs.get .rax = 0#64
  · rw [if_pos yes,if_pos yes]
    rw [if_pos yes] at p
    obtain ⟨k,n,q⟩ := point_step (taggedKey s) (h.live.trans live) (by rw [p,BitVec.add_assoc];exact done)
      (by rw [z.entry,temp];exact room.point)
    refine ⟨h.trans k,?_,?_⟩
    · rw [n,z.entry,temp,m]
      rfl
    · rw [q,p,BitVec.add_assoc];rfl
  · rw [if_neg yes,if_neg yes]
    rw [if_neg yes] at p
    obtain ⟨k,n,q⟩ := bad_tag (taggedKey s) (h.live.trans live)
    refine ⟨h.trans k,?_,?_⟩
    · rw [n,z.entry,m]
      rfl
    · rw [q,p,BitVec.add_assoc];rfl

theorem commit_updated (room : Space r i f) (a : InSlot r i s) (sp : s.regs.get .rsp = f.low)
    (live : s.ms = none) (bad : canonical (s.rip+288#64) = true) (done : canonical (s.rip+295#64) = true)
    (status : s.regs.get .rax = BlsKeyValidatePoint.status (r.keyAt (byteView s.mem) i))
    (miss : ¬(r.entryAt (byteView s.mem) i).hit (r.keyAt (byteView s.mem) i))
    (point : PointResult r i (byteView s.mem) f.low) :
    Steady s (commit s) ∧ Updated r f.area i (byteView s.mem) (byteView (commit s).mem) ∧
      (commit s).rip = s.rip+295#64 := by
  obtain ⟨h,m,p⟩ := commit_effect room a sp live bad done
  refine ⟨h,?_,p⟩
  rw [m,status]
  exact write_first_updated room.valid room.active room.apart room.temp.1 room.temp.2 miss point

end Crypto.BlsKeyCacheFill.X86_64
