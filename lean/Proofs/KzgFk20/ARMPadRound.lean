import Proofs.KzgFk20.ARMLatch
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}

def padRound (s : State) := runDecoded padNext (runDecoded pad s)
def padTrace (s : State) := decodedEvents pad s ++ decodedEvents padNext (runDecoded pad s)

theorem Filling.fill (h : w.Filling b s e) (he : e < 128) :
    w.Parent b s (decodedEvents pad s) (runDecoded pad s) ∧
    w.At b (runDecoded pad s) 268 e ∧ view (runDecoded pad s) = (h.block he).after 18 := by
  have a := h.before he
  have entry := h.beginPad he
  have result := pad_finish entry (h.permit he)
  have path : w.Parent b s (decodedEvents pad s) (runDecoded pad s) :=
    pad_replay entry (h.permit he) a.mark.pc a.ready.code a.mark.live
  exact ⟨path,⟨a.ready.keep path,a.mark.padded result⟩,result.mem⟩

theorem Filling.run (h : w.Filling b s e) (he : e < 128) (lo : 63 ≤ e) :
    w.Parent b s (padTrace s) (padRound s) ∧
    w.Filling b (padRound s) (e+1) ∧
    Preserved w.req w.frame (view s) (view (padRound s)) ∧
    ∀ (st : TrustedSetup) (m : Arm64.Memory), Building w.req st m (view s) e →
      Building w.req st m (view (padRound s)) (e+1) := by
  obtain ⟨first,mid,mem⟩ := h.fill he
  obtain ⟨next,exit,same⟩ := mid.follow_padNext he
  have write : view (padRound s) = (h.block he).after 18 := same.trans mem
  have eq := (pad_frame w.layout he (view s)).keep w.layout (w.layout.point_write he)
  refine ⟨first.append next,⟨exit,?_⟩,?_,?_⟩
  · rw [write];exact w.pool.keep h.one eq.frame
  · rw [write];exact eq
  · intro st m before
    rw [write]
    exact before.pad w.layout lo he

theorem Filling.trace (h : w.Filling b s e) (g : w.Filling b' t e) (he : e < 128) :
    padTrace s = padTrace t ∧ (padTrace s).length = 27 := by
  have same : SamePad s t (h.block he) (g.block he) :=
    ⟨h.here.pcEq g.here,h.here.mark.stack.trans g.here.mark.stack.symm,h.permit he,g.permit he,rfl,rfl⟩
  have front := pad_trace (h.beginPad he) (g.beginPad he) same
  have back := (h.fill he).2.1.padNext_pair (g.fill he).2.1 he
  unfold padTrace
  exact ⟨by rw [front.1,back.1],by rw [List.length_append,front.2,back.2]⟩

#print axioms Filling.run
#print axioms Filling.trace

end Session

end Crypto.Kzg.Fk20.ARM64
