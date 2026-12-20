import Proofs.BlsFastAggregateVerifyCached.X86PublishTag
import Proofs.BlsFastAggregateVerifyCached.WriteRooms

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Publish

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.X86_64 (Steady src dst keyTested key_test copyWord keyMove key_move storeStatus tag_effect copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)


open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsKeyCacheFill (Request writeKeyFirst writeKeyLast)
open Crypto.X86_64 (byteView)

variable {r : Request} {i : Nat} {f : Stack} {s t : Cpu}

structure Located (r : Request) (i : Nat) (s : Cpu) : Prop where
  entry : s.regs.get .r15 = (r.slot i).base
  key : s.regs.get .r14 = (r.input i).base

theorem Located.keep (w : Located r i s) (h : Steady s t) :
    Located r i t := ⟨h.entry.trans w.entry,h.key.trans w.key⟩

def commit (s : Cpu) :=
  if s.regs.get .rax = 0#64 then taggedPoint (taggedKey s) else execute setInvalid (taggedKey s)

theorem commit_effect (room : WriteRooms r i f) (a : Located r i s) (sp : s.regs.get .rsp = f.body)
    (live : s.ms = none) (bad : canonical (s.rip+292#64) = true)
    (reject : canonical (s.rip+449#64) = true) (done : canonical (s.rip+304#64) = true) :
    Steady s (commit s) ∧ (byteView (commit s).mem) = writeKeyFirst r i (byteView s.mem) (temporary f).base (s.regs.get .rax) ∧
      (commit s).rip = s.rip + if s.regs.get .rax = 0#64 then 304#64 else 449#64 := by
  obtain ⟨h,m,p⟩ := key_step s live bad (by rw [a.entry,a.key];exact room.key)
  rw [a.entry,a.key] at m
  have z := a.keep h
  have temp : (taggedKey s).regs.get .rsp + 144#64 = (temporary f).base := by rw [h.stack,sp];rfl
  unfold commit writeKeyFirst
  by_cases yes : s.regs.get .rax = 0#64
  · rw [if_pos yes,if_pos yes,if_pos yes]
    rw [if_pos yes] at p
    obtain ⟨k,n,q⟩ := point_step (taggedKey s) (h.live.trans live) (by rw [p,BitVec.add_assoc];exact done)
      (by rw [z.entry,temp];exact room.point)
    refine ⟨h.trans k,?_,?_⟩
    · rw [n,z.entry,temp,m]
      rfl
    · rw [q,p,BitVec.add_assoc];rfl
  · rw [if_neg yes,if_neg yes,if_neg yes]
    rw [if_neg yes] at p
    obtain ⟨k,n,q⟩ := bad_tag (taggedKey s) (h.live.trans live) (by rw [p,BitVec.add_assoc];exact reject)
    refine ⟨h.trans k,?_,?_⟩
    · rw [n,z.entry,m]
      rfl
    · rw [q,p,BitVec.add_assoc];rfl

#print axioms Located.keep
#print axioms commit_effect

end Crypto.BlsFastAggregateVerifyCached.X86_64.Publish
