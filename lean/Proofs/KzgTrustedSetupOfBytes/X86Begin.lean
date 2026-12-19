import Proofs.KzgTrustedSetupOfBytes.X86Entry

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

open Wrapper (moveLog)
attribute [local irreducible] start prepared

open Crypto.BlsXmd.X86_64 (record)

theorem Entry.at_moves (p : Entry l base fast auth a) : (start a).rip = base + 14#64 := by
  rw [p.capture.pc,p.regs.pc]

theorem Entry.moves (p : Entry l base fast auth a) :
    LinkedReplay (profileWrapperFamily fast base) auth (start a) (moveLog (start a)) (prepared a) := by
  unfold prepared
  exact Wrapper.moves_linked p.at_moves p.capture.live (p.image _ (p.effect.effect l.out)) p.code

theorem Entry.begin_pair (p : Entry l base fast auth a) (q : Entry l base fast right b) (sp : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e : List Event, e.length = 11 ∧ LinkedReplay (profileWrapperFamily fast base) auth a e (prepared a) ∧
      LinkedReplay (profileWrapperFamily fast base) right b e (prepared b) := by
  have eq : moveLog (start a) = moveLog (start b) := by
    rw [moveLog,moveLog,p.at_moves,q.at_moves]
  have left : LinkedReplay (profileWrapperFamily fast base) auth a (Wrapper.captureEvents base (a.regs.get .rsp)) (start a) := by
    unfold start
    exact Wrapper.capture_linked p.regs.pc p.regs.live (p.image a ⟨.refl _,fun _ _ _ => rfl⟩) p.code
      (Wrapper.capture_grants _ _ p.regs.live p.save)
  have right : LinkedReplay (profileWrapperFamily fast base) right b (Wrapper.captureEvents base (b.regs.get .rsp)) (start b) := by
    unfold start
    exact Wrapper.capture_linked q.regs.pc q.regs.live (q.image b ⟨.refl _,fun _ _ _ => rfl⟩) q.code
      (Wrapper.capture_grants _ _ q.regs.live q.save)
  rw [← sp] at right
  exact ⟨Wrapper.captureEvents base (a.regs.get .rsp) ++ moveLog (start a),rfl,left.append p.moves,
    right.append (by rw [eq]; exact q.moves)⟩

#print axioms Entry.at_moves
#print axioms Entry.moves
#print axioms Entry.begin_pair

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
