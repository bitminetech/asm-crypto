import Proofs.KzgFk20.X86Session
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}

theorem At.follow_linearNext (a : w.At b s 160 e) (he : e < 64) :
    w.Parent b s (parentTrace linearNext s) (execute linearNext s) ∧
    w.At b (execute linearNext s) (if e+1 < 64 then 57 else 170) (e+1) ∧
    view (execute linearNext s) = view s := by
  obtain ⟨next,mem⟩ := a.mark.linearNext he (a.ready.canonicalAt 57 (by cases w.adx <;> decide +kernel))
  have path := a.ready.path (fragments w.adx).linearNextOK a.mark.pc linearNext_grants next.live
  exact ⟨path,⟨a.ready.keep path,next⟩,by unfold view;rw [mem]⟩

theorem At.linearNext_pair (a : w.At b s 160 e) (g : w.At b' t 160 e) (he : e < 64) :
    parentTrace linearNext s = parentTrace linearNext t ∧ (parentTrace linearNext s).length = 3 :=
  linearNext_public (a.pcEq g) (a.spEq g) a.mark.live g.mark.live

theorem At.follow_padNext (a : w.At b s 352 e) (he : e < 128) :
    w.Parent b s (parentTrace padNext s) (execute padNext s) ∧
    w.At b (execute padNext s) (if e+1 < 128 then 176 else 369) (e+1) ∧
    view (execute padNext s) = view s := by
  obtain ⟨next,mem⟩ := a.mark.padNext he (a.ready.canonicalAt 176 (by cases w.adx <;> decide +kernel))
  have path := a.ready.path (fragments w.adx).padNextOK a.mark.pc padNext_grants next.live
  exact ⟨path,⟨a.ready.keep path,next⟩,by unfold view;rw [mem]⟩

theorem At.padNext_pair (a : w.At b s 352 e) (g : w.At b' t 352 e) (he : e < 128) :
    parentTrace padNext s = parentTrace padNext t ∧ (parentTrace padNext s).length = 3 :=
  padNext_public (a.pcEq g) (a.spEq g) a.mark.live g.mark.live

theorem At.follow_compressNext (a : w.At b s 477 e) (he : e < 128) :
    w.Parent b s (parentTrace compressNext s) (execute compressNext s) ∧
    w.At b (execute compressNext s) (if e+1 < 128 then 450 else 490) (e+1) ∧
    view (execute compressNext s) = view s := by
  obtain ⟨next,mem⟩ := a.mark.compressNext he (a.ready.canonicalAt 450 (by cases w.adx <;> decide +kernel))
  have path := a.ready.path (fragments w.adx).compressNextOK a.mark.pc compressNext_grants next.live
  exact ⟨path,⟨a.ready.keep path,next⟩,by unfold view;rw [mem]⟩

theorem At.compressNext_pair (a : w.At b s 477 e) (g : w.At b' t 477 e) (he : e < 128) :
    parentTrace compressNext s = parentTrace compressNext t ∧ (parentTrace compressNext s).length = 3 :=
  compressNext_public (a.pcEq g) (a.spEq g) a.mark.live g.mark.live

theorem Ready.shiftStart (a : w.Ready b s) (h : Held w.req w.frame s)
    (pc : s.rip = w.base + word 51) :
    w.Parent b s (parentTrace shiftStart s) (execute shiftStart s) ∧
    w.At b (execute shiftStart s) 57 1 ∧
    view (execute shiftStart s) = view s := by
  obtain ⟨next,mem⟩ := h.shiftStart pc
  have path := a.path (fragments w.adx).shiftStartOK pc shiftStart_grants next.live
  exact ⟨path,⟨a.keep path,next⟩,by unfold view;rw [mem]⟩

theorem Ready.padStart (a : w.Ready b s) (h : Working w.req w.frame s)
    (pc : s.rip = w.base + word 170) :
    w.Parent b s (parentTrace padStart s) (execute padStart s) ∧
    w.At b (execute padStart s) 176 63 ∧
    view (execute padStart s) = view s := by
  obtain ⟨next,mem⟩ := h.padStart pc
  have path := a.path (fragments w.adx).padStartOK pc padStart_grants next.live
  exact ⟨path,⟨a.keep path,next⟩,by unfold view;rw [mem]⟩

theorem Ready.proofStart (a : w.Ready b s) (h : Working w.req w.frame s)
    (pc : s.rip = w.base + word 447) :
    w.Parent b s (parentTrace proofStart s) (execute proofStart s) ∧
    w.At b (execute proofStart s) 450 0 ∧
    view (execute proofStart s) = view s := by
  obtain ⟨next,mem⟩ := h.proofStart pc
  have path := a.path (fragments w.adx).proofStartOK pc proofStart_grants next.live
  exact ⟨path,⟨a.keep path,next⟩,by unfold view;rw [mem]⟩

end Session

end Crypto.Kzg.Fk20.X86_64
