import Proofs.BlsKeyCacheFill.Temporary
import Proofs.BlsKeyCacheFill.RISCVTag

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.BlsFp12Conjugate (copyWords)
variable {f : Stack}

def commit (s : CPU) :=
  if s.reg 10#5 = 0#64 then taggedPoint (taggedKey s) else execute invalidEntry (taggedKey s)

theorem commit_effect (room : Space r i f) (a : InSlot r i s) (sp : s.reg 2#5 = f.low) :
    Steady s (commit s) ∧ (commit s).mem = writeKeyFirst r i s.mem f.low (s.reg 10#5) ∧
      (commit s).pc = s.pc+72#64 := by
  obtain ⟨h,m,p⟩ := key_step s (by rw [a.entry,a.key];exact room.key)
  rw [a.entry,a.key] at m
  have z := a.keep h
  have temp := h.stack.trans sp
  unfold commit writeKeyFirst
  by_cases yes : s.reg 10#5 = 0#64
  · rw [if_pos yes,if_pos yes]
    rw [if_pos yes] at p
    obtain ⟨k,n,q⟩ := point_step (taggedKey s)
      (by rw [z.entry,temp];exact room.point)
    refine ⟨h.trans k,?_,?_⟩
    · rw [n,z.entry,temp,m]
      rfl
    · rw [q,p,BitVec.add_assoc];rfl
  · rw [if_neg yes,if_neg yes]
    rw [if_neg yes] at p
    obtain ⟨k,n,q⟩ := bad_tag (taggedKey s)
    refine ⟨h.trans k,?_,?_⟩
    · rw [n,z.entry,m]
      rfl
    · rw [q,p,BitVec.add_assoc];rfl

theorem commit_updated (room : Space r i f) (a : InSlot r i s) (sp : s.reg 2#5 = f.low)
    (status : s.reg 10#5 = BlsKeyValidatePoint.status (r.keyAt s.mem i))
    (miss : ¬(r.entryAt s.mem i).hit (r.keyAt s.mem i))
    (point : PointResult r i s.mem f.low) :
    Steady s (commit s) ∧ Updated r f.area i s.mem (commit s).mem ∧
      (commit s).pc = s.pc+72#64 := by
  obtain ⟨h,m,p⟩ := commit_effect room a sp
  refine ⟨h,?_,p⟩
  rw [m,status]
  exact write_first_updated room.valid room.active room.apart room.temp.1 room.temp.2 miss point

end Crypto.BlsKeyCacheFill.RISCV64
