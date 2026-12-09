import Proofs.P256PublicKey.X86Accepted

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointMul.X86_64 (restoreCode)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

def nativeBound : Nat := max acceptedBound (openingCode.length + gate.length + restoreCode.length)

def OutputMatches (s out : Cpu) : Prop :=
  match derive (inputValue s) with
  | none => ∀ p, (output s).Contains p → out.mem.read p = s.mem.read p
  | some bytes => ∀ i : Fin 65, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (bytes.get i).toBitVec

structure NativeResult (s out : Cpu) : Prop where
  status : out.regs.get .rax = if (derive (inputValue s)).isSome then 0#64 else 4#64
  output : OutputMatches s out
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  outside : ∀ p, ¬(frame s).Contains p → ¬(Crypto.P256.PublicKey.X86_64.output s).Contains p → out.mem.read p = s.mem.read p
  live : out.ms = none

theorem native_execution {base : Val} {a : Authority} {s : Cpu}
    (c : Entry base a s) (place : Placement base a s) (lit : TableValues base s)
    (extents : AffineCodeExtents base) :
    ∃ out events, LinkedReplay (family base) a s events out ∧ NativeResult s out ∧ events.length ≤ nativeBound := by
  cases h : valid (inputValue s) with
  | false =>
    obtain ⟨path, result⟩ := rejected_replay c h
    have ref : derive (inputValue s) = none := by simp [derive, h]
    refine ⟨_, _, path, ⟨?_, ?_, result.stack, result.pc, result.saved, ?_, result.live⟩, ?_⟩
    · rw [ref]; exact result.status
    · unfold OutputMatches
      rw [ref]
      intro p within
      exact result.outside p (fun hit => c.frameOutput p ⟨hit, within⟩)
    · intro p away _; exact result.outside p away
    · simp only [List.length_append, parent_trace_length]
      exact Nat.le_max_right _ _
  | true =>
    obtain ⟨out, events, path, result, bytes, bound⟩ := accepted_execution c place lit extents h
    let q := PointMul.reference (inputValue s) generator
    have ref : derive (inputValue s) = some (encode (PointAffine.reference ⟨q.x, q.y, q.z⟩)) := by
      simp [derive, h, q]
    refine ⟨out, events, path, ⟨?_, ?_, result.stack, result.pc, result.saved, result.outside, result.live⟩, ?_⟩
    · rw [ref]; exact result.status
    · unfold OutputMatches
      rw [ref]
      exact bytes
    · exact bound.trans (Nat.le_max_left _ _)

end Crypto.P256.PublicKey.X86_64
