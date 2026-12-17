import Proofs.KzgFk20.ARMSession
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

theorem At.follow_linearNext (a : w.At b s 156 e) (he : e < 64) :
    w.Parent b s (decodedEvents linearNext s) (runDecoded linearNext s) ∧
    w.At b (runDecoded linearNext s) (if e+1 < 64 then 80 else 168) (e+1) ∧
    view (runDecoded linearNext s) = view s := by
  obtain ⟨next,mem⟩ := a.mark.linearNext he
  have path := a.ready.path fragments.linearNextOK a.mark.pc next.live
  exact ⟨path,⟨a.ready.keep path,next⟩,by unfold view;rw [mem]⟩

theorem At.linearNext_pair (a : w.At b s 156 e) (g : w.At b' t 156 e) (he : e < 64) :
    decodedEvents linearNext s = decodedEvents linearNext t ∧ (decodedEvents linearNext s).length = 3 :=
  linearNext_public (a.pcEq g) (a.spEq g) ((a.follow_linearNext he).2.1.mark.pc.trans (g.follow_linearNext he).2.1.mark.pc.symm)

theorem At.follow_padNext (a : w.At b s 268 e) (he : e < 128) :
    w.Parent b s (decodedEvents padNext s) (runDecoded padNext s) ∧
    w.At b (runDecoded padNext s) (if e+1 < 128 then 172 else 280) (e+1) ∧
    view (runDecoded padNext s) = view s := by
  obtain ⟨next,mem⟩ := a.mark.padNext he
  have path := a.ready.path fragments.padNextOK a.mark.pc next.live
  exact ⟨path,⟨a.ready.keep path,next⟩,by unfold view;rw [mem]⟩

theorem At.padNext_pair (a : w.At b s 268 e) (g : w.At b' t 268 e) (he : e < 128) :
    decodedEvents padNext s = decodedEvents padNext t ∧ (decodedEvents padNext s).length = 3 :=
  padNext_public (a.pcEq g) (a.spEq g) ((a.follow_padNext he).2.1.mark.pc.trans (g.follow_padNext he).2.1.mark.pc.symm)

theorem At.follow_compressNext (a : w.At b s 360 e) (he : e < 128) :
    w.Parent b s (decodedEvents compressNext s) (runDecoded compressNext s) ∧
    w.At b (runDecoded compressNext s) (if e+1 < 128 then 340 else 372) (e+1) ∧
    view (runDecoded compressNext s) = view s := by
  obtain ⟨next,mem⟩ := a.mark.compressNext he
  have path := a.ready.path fragments.compressNextOK a.mark.pc next.live
  exact ⟨path,⟨a.ready.keep path,next⟩,by unfold view;rw [mem]⟩

theorem At.compressNext_pair (a : w.At b s 360 e) (g : w.At b' t 360 e) (he : e < 128) :
    decodedEvents compressNext s = decodedEvents compressNext t ∧ (decodedEvents compressNext s).length = 3 :=
  compressNext_public (a.pcEq g) (a.spEq g) ((a.follow_compressNext he).2.1.mark.pc.trans (g.follow_compressNext he).2.1.mark.pc.symm)

theorem Ready.shiftStart (a : w.Ready b s) (h : Held w.req w.frame s)
    (pc : s.pc = w.base + word 68) :
    w.Parent b s (decodedEvents shiftStart s) (runDecoded shiftStart s) ∧
    w.At b (runDecoded shiftStart s) 80 1 ∧
    view (runDecoded shiftStart s) = view s := by
  obtain ⟨next,mem⟩ := h.shiftStart pc
  have path := a.path fragments.shiftStartOK pc next.live
  exact ⟨path,⟨a.keep path,next⟩,by unfold view;rw [mem]⟩

theorem Ready.padStart (a : w.Ready b s) (h : Working w.req w.frame s)
    (pc : s.pc = w.base + word 168) :
    w.Parent b s (decodedEvents padStart s) (runDecoded padStart s) ∧
    w.At b (runDecoded padStart s) 172 63 ∧
    view (runDecoded padStart s) = view s := by
  obtain ⟨next,mem⟩ := h.padStart pc
  have path := a.path fragments.padStartOK pc next.live
  exact ⟨path,⟨a.keep path,next⟩,by unfold view;rw [mem]⟩

theorem Ready.proofStart (a : w.Ready b s) (h : Working w.req w.frame s)
    (pc : s.pc = w.base + word 336) :
    w.Parent b s (decodedEvents proofStart s) (runDecoded proofStart s) ∧
    w.At b (runDecoded proofStart s) 340 0 ∧
    view (runDecoded proofStart s) = view s := by
  obtain ⟨next,mem⟩ := h.proofStart pc
  have path := a.path fragments.proofStartOK pc next.live
  exact ⟨path,⟨a.keep path,next⟩,by unfold view;rw [mem]⟩

end Session

end Crypto.Kzg.Fk20.ARM64
