import Proofs.BlsFastAggregateVerifyCached.RISCVPublishTag
import Proofs.BlsFastAggregateVerifyCached.WriteRooms

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.RISCV64 (keyStart copy_prefix_memory copy_prefix_registers CopyPrefixRegisters)
open Crypto.BlsFp12Conjugate (copyWords)


open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsKeyCacheFill (Request writeKeyFirst writeKeyLast)

variable {r : Request} {i : Nat} {f : Stack} {s t : CPU}

structure Located (r : Request) (i : Nat) (s : CPU) : Prop where
  entry : s.reg 26#5 = (r.slot i).base
  key : s.reg 25#5 = (r.input i).base

theorem Located.keep (w : Located r i s) (h : Steady s t) :
    Located r i t := ⟨h.entry.trans w.entry,h.key.trans w.key⟩

def commit (s : CPU) :=
  if s.reg 10#5 = 0#64 then taggedPoint (taggedKey s) else execute invalidEntry (taggedKey s)

theorem commit_effect (room : WriteRooms r i f) (a : Located r i s) (sp : s.reg 2#5 = f.body) :
    Steady s (commit s) ∧ (commit s).mem = writeKeyFirst r i s.mem (temporary f).base (s.reg 10#5) ∧
      (commit s).pc = s.pc + if s.reg 10#5 = 0#64 then 76#64 else 154#64 := by
  obtain ⟨h,m,p⟩ := key_step s (by rw [a.entry,a.key];exact room.key)
  rw [a.entry,a.key] at m
  have z := a.keep h
  have temp : (taggedKey s).reg 2#5 + 144#64 = (temporary f).base := by rw [h.stack,sp];rfl
  unfold commit writeKeyFirst
  by_cases yes : s.reg 10#5 = 0#64
  · rw [if_pos yes,if_pos yes,if_pos yes]
    rw [if_pos yes] at p
    obtain ⟨k,n,q⟩ := point_step (taggedKey s)
      (by rw [z.entry,temp];exact room.point)
    refine ⟨h.trans k,?_,?_⟩
    · rw [n,z.entry,temp,m]
      rfl
    · rw [q,p,BitVec.add_assoc];rfl
  · rw [if_neg yes,if_neg yes,if_neg yes]
    rw [if_neg yes] at p
    obtain ⟨k,n,q⟩ := bad_tag (taggedKey s)
    refine ⟨h.trans k,?_,?_⟩
    · rw [n,z.entry,m]
      rfl
    · rw [q,p,BitVec.add_assoc];rfl

#print axioms Located.keep
#print axioms commit_effect

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish
