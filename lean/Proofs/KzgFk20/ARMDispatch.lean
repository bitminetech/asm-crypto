import Proofs.KzgFk20.ARMLinearTrace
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

open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

theorem At.linear_path (a : w.At b s 80 (e+1)) (he : e < 63) :
    w.Parent b s (decodedEvents linearArgs s) (runDecoded linearArgs s) ∧
    LinearReady w (runDecoded linearArgs s) e ∧
    view (runDecoded linearArgs s) = Fk20.mark w.req e (view s) := by
  obtain ⟨ready,mem⟩ := a.prepare_linear he
  exact ⟨a.ready.path fragments.linearArgsOK a.mark.pc ready.regs.live,ready,mem⟩

theorem At.linear_public (a : w.At b s 80 (e+1)) (g : w.At b' t 80 (e+1)) :
    decodedEvents linearArgs s = decodedEvents linearArgs t ∧ (decodedEvents linearArgs s).length = 18 := by
  obtain ⟨x,y⟩ := a.ready.write_headers e
  obtain ⟨u,v⟩ := g.ready.write_headers e
  exact linearArgs_public (a.pcEq g) (a.spEq g) (a.mark.work.trans g.mark.work.symm)
    (by rw [a.mark.work];exact x) (by rw [a.mark.work];exact y)
    (by rw [g.mark.work];exact u) (by rw [g.mark.work];exact v)

theorem At.roots_path (a : w.At b s 280 e) :
    w.Parent b s (decodedEvents rootsArgs s) (runDecoded rootsArgs s) ∧
    RootsReady w (runDecoded rootsArgs s) e ∧
    view (runDecoded rootsArgs s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_roots
  exact ⟨a.ready.path fragments.rootsArgsOK a.mark.pc ready.regs.live,ready,mem⟩

theorem At.roots_public (a : w.At b s 280 e) (g : w.At b' t 280 e) :
    decodedEvents rootsArgs s = decodedEvents rootsArgs t ∧ (decodedEvents rootsArgs s).length = 4 := by
  exact rootsArgs_public (a.pcEq g) (a.spEq g)

theorem At.fft_path (a : w.At b s 300 e) :
    w.Parent b s (decodedEvents fftArgs s) (runDecoded fftArgs s) ∧
    FftReady w (runDecoded fftArgs s) e ∧
    view (runDecoded fftArgs s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_fft
  exact ⟨a.ready.path fragments.fftArgsOK a.mark.pc ready.regs.live,ready,mem⟩

theorem At.fft_public (a : w.At b s 300 e) (g : w.At b' t 300 e) :
    decodedEvents fftArgs s = decodedEvents fftArgs t ∧ (decodedEvents fftArgs s).length = 4 := by
  exact fftArgs_public (a.pcEq g) (a.spEq g)

theorem At.reversal_path (a : w.At b s 320 e) :
    w.Parent b s (decodedEvents reversalArgs s) (runDecoded reversalArgs s) ∧
    ReversalReady w (runDecoded reversalArgs s) e ∧
    view (runDecoded reversalArgs s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_reversal
  exact ⟨a.ready.path fragments.reversalArgsOK a.mark.pc ready.regs.live,ready,mem⟩

theorem At.reversal_public (a : w.At b s 320 e) (g : w.At b' t 320 e) :
    decodedEvents reversalArgs s = decodedEvents reversalArgs t ∧ (decodedEvents reversalArgs s).length = 3 := by
  exact reversalArgs_public (a.pcEq g) (a.spEq g)

theorem At.compress_path (a : w.At b s 340 e) :
    w.Parent b s (decodedEvents compressArgs s) (runDecoded compressArgs s) ∧
    CompressReady w (runDecoded compressArgs s) e ∧
    view (runDecoded compressArgs s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_compress
  exact ⟨a.ready.path fragments.compressArgsOK a.mark.pc ready.regs.live,ready,mem⟩

theorem At.compress_public (a : w.At b s 340 e) (g : w.At b' t 340 e) :
    decodedEvents compressArgs s = decodedEvents compressArgs t ∧ (decodedEvents compressArgs s).length = 4 := by
  exact compressArgs_public (a.pcEq g) (a.spEq g)

end Session

end Crypto.Kzg.Fk20.ARM64
