import Proofs.KzgFk20.RISCVSession
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}

theorem At.follow_linearNext (a : w.At b s 144 e) (he : e < 64) :
    w.Parent b s (observations linearNext s) (execute linearNext s) ∧
    w.At b (execute linearNext s) (if e+1 < 64 then 64 else 154) (e+1) ∧
    view (execute linearNext s) = view s := by
  obtain ⟨next,mem⟩ := a.mark.linearNext he
  have path := a.ready.path fragments.linearNextOK a.mark.pc linearNext_grants
  exact ⟨path,⟨a.ready.keep path,next⟩,by unfold view;rw [mem]⟩

theorem At.linearNext_pair (a : w.At b s 144 e) (g : w.At b' t 144 e) (he : e < 64) :
    observations linearNext s = observations linearNext t ∧ (observations linearNext s).length = 3 :=
  linearNext_public (a.pcEq g)

theorem At.follow_padNext (a : w.At b s 256 e) (he : e < 128) :
    w.Parent b s (observations padNext s) (execute padNext s) ∧
    w.At b (execute padNext s) (if e+1 < 128 then 158 else 266) (e+1) ∧
    view (execute padNext s) = view s := by
  obtain ⟨next,mem⟩ := a.mark.padNext he
  have path := a.ready.path fragments.padNextOK a.mark.pc padNext_grants
  exact ⟨path,⟨a.ready.keep path,next⟩,by unfold view;rw [mem]⟩

theorem At.padNext_pair (a : w.At b s 256 e) (g : w.At b' t 256 e) (he : e < 128) :
    observations padNext s = observations padNext t ∧ (observations padNext s).length = 3 :=
  padNext_public (a.pcEq g)

theorem At.follow_compressNext (a : w.At b s 366 e) (he : e < 128) :
    w.Parent b s (observations compressNext s) (execute compressNext s) ∧
    w.At b (execute compressNext s) (if e+1 < 128 then 342 else 376) (e+1) ∧
    view (execute compressNext s) = view s := by
  obtain ⟨next,mem⟩ := a.mark.compressNext he
  have path := a.ready.path fragments.compressNextOK a.mark.pc compressNext_grants
  exact ⟨path,⟨a.ready.keep path,next⟩,by unfold view;rw [mem]⟩

theorem At.compressNext_pair (a : w.At b s 366 e) (g : w.At b' t 366 e) (he : e < 128) :
    observations compressNext s = observations compressNext t ∧ (observations compressNext s).length = 3 :=
  compressNext_public (a.pcEq g)

theorem Ready.shiftStart (a : w.Ready b s) (h : Held w.req w.frame s)
    (pc : s.pc = w.base + word 54) :
    w.Parent b s (observations shiftStart s) (execute shiftStart s) ∧
    w.At b (execute shiftStart s) 64 1 ∧
    view (execute shiftStart s) = view s := by
  obtain ⟨next,mem⟩ := h.shiftStart pc
  have path := a.path fragments.shiftStartOK pc shiftStart_grants
  exact ⟨path,⟨a.keep path,next⟩,by unfold view;rw [mem]⟩

theorem Ready.padStart (a : w.Ready b s) (h : Working w.req w.frame s)
    (pc : s.pc = w.base + word 154) :
    w.Parent b s (observations padStart s) (execute padStart s) ∧
    w.At b (execute padStart s) 158 63 ∧
    view (execute padStart s) = view s := by
  obtain ⟨next,mem⟩ := h.padStart pc
  have path := a.path fragments.padStartOK pc padStart_grants
  exact ⟨path,⟨a.keep path,next⟩,by unfold view;rw [mem]⟩

theorem Ready.proofStart (a : w.Ready b s) (h : Working w.req w.frame s)
    (pc : s.pc = w.base + word 340) :
    w.Parent b s (observations proofStart s) (execute proofStart s) ∧
    w.At b (execute proofStart s) 342 0 ∧
    view (execute proofStart s) = view s := by
  obtain ⟨next,mem⟩ := h.proofStart pc
  have path := a.path fragments.proofStartOK pc proofStart_grants
  exact ⟨path,⟨a.keep path,next⟩,by unfold view;rw [mem]⟩

end Session

end Crypto.Kzg.Fk20.RISCV64
