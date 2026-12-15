import Proofs.Secp256k1ECDH.X86Pair

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1.PointMul.X86_64 (restoreCode)

attribute [local irreducible] LiftX.lift initialKey

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

def nativeBound : Nat := max acceptedBound (LiftX.X86_64.stepBound + 32 + gate.length + restoreCode.length)

def expected (s : Cpu) := derive (initialKey s) (inputValue s)

def statusCode : Outcome → Val
  | .invalidPeer => 5#64
  | .invalidScalar => 4#64
  | .shared _ => 0#64

def OutputMatches (s out : Cpu) : Prop :=
  match expected s with
  | .shared bytes => ∀ i : Fin 33, out.mem.read (s.regs.get .rdx + BitVec.ofNat 64 i.val) = (bytes.get i).toBitVec
  | _ => ∀ p, (output s).Contains p → out.mem.read p = s.mem.read p

structure NativeResult (s out : Cpu) : Prop where
  status : out.regs.get .rax = statusCode (expected s)
  output : OutputMatches s out
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  outside : ∀ p, ¬(frame s).Contains p → ¬(Crypto.Secp256k1.ECDH.X86_64.output s).Contains p → out.mem.read p = s.mem.read p
  live : out.ms = none


theorem native_execution {base : Val} (c : Call base) :
    ∃ out events, LinkedReplay (family base) c.authority c.cpu events out ∧
      NativeResult c.cpu out ∧ events.length ≤ nativeBound := by
  obtain ⟨x,_,ev,run,_,rx,_,len⟩ := validated_pair c c ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases peer : basePoint (initialKey c.cpu) with
  | none =>
    obtain ⟨path,r⟩ := peer_rejected c.entry run rx peer
    have ref : expected c.cpu = .invalidPeer := by rw [expected,derive_eq,peer]
    refine ⟨_,_,path,⟨?_,?_,r.stack,r.pc,r.saved,fun p h _ => r.outside p h,r.live⟩,?_⟩
    · rw [ref]; exact r.status
    · unfold OutputMatches
      rw [ref]
      exact fun p h => r.outside p (fun near => c.entry.frameOutput p ⟨near,h⟩)
    · simp only [List.length_append,parent_trace_length]
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      omega
  | some q =>
    letI : Prefix c.cpu := completePrefix c.cpu x ev q
    have a := peer_accepted c.entry run rx len peer
    cases h : valid (inputValue c.cpu) with
    | false =>
      obtain ⟨path,r⟩ := rejected_replay a h
      have ref : expected c.cpu = .invalidScalar := by simp [expected,derive_eq,peer,h]
      refine ⟨_,_,path,⟨?_,?_,r.stack,r.pc,r.saved,fun p hit _ => r.outside p hit,r.live⟩,?_⟩
      · rw [ref]; exact r.status
      · unfold OutputMatches
        rw [ref]
        exact fun p hit => r.outside p (fun near => c.entry.frameOutput p ⟨near,hit⟩)
      · simp only [List.length_append,parent_trace_length]
        apply Nat.le_trans _ (Nat.le_max_right _ _)
        have := a.count
        omega
    | true =>
      obtain ⟨out,events,path,r,bytes,bound⟩ := accepted_execution a c.placement c.literals c.extents h
      have ref : expected c.cpu = .shared (shared (inputValue c.cpu) q) := by simp [expected,derive_eq,peer,h]
      refine ⟨out,events,path,⟨?_,?_,r.stack,r.pc,r.saved,r.outside,r.live⟩,bound.trans (Nat.le_max_left _ _)⟩
      · rw [ref]; exact r.status
      · unfold OutputMatches
        rw [ref]
        exact bytes

end Crypto.Secp256k1.ECDH.X86_64
