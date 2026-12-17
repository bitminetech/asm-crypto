import Proofs.KzgFk20.RISCVLinearTrace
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

open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

theorem At.linear_allowed (a : w.At b s 64 (e+1)) : DataGrants linearArgs s := by
  have h := a.ready
  have v := w.layout.valid
  have x : s.mem.canWrite w.req.length.base 8 = true := by
    simpa using caller_region_write _ _ v.length (fun p hp => h.write p (.inl (.inl (v.length_inside p hp)))) 0 8
      (by change 0+8 ≤ 8;decide)
  have y : s.mem.canWrite (w.req.arena e).base 8 = true := by
    simpa using caller_region_write _ _ (v.arena e) (fun p hp => h.write p (.inl (.inl (v.arena_inside e p hp)))) 0 8
      (by change 0+8 ≤ G1Lincomb.required (width e);unfold G1Lincomb.required;omega)
  apply linearArgs_grants <;> rw [a.mark.work]
  · exact x
  · exact y
  · exact w.layout.aligned.length
  · exact w.layout.aligned.arena e

theorem At.linear_path (a : w.At b s 64 (e+1)) (he : e < 63) :
    w.Parent b s (observations linearArgs s) (execute linearArgs s) ∧
    LinearReady w (execute linearArgs s) e ∧
    view (execute linearArgs s) = Fk20.mark w.req e (view s) := by
  obtain ⟨ready,mem⟩ := a.prepare_linear he
  exact ⟨a.ready.path fragments.linearArgsOK a.mark.pc a.linear_allowed,ready,mem⟩

theorem At.linear_public (a : w.At b s 64 (e+1)) (g : w.At b' t 64 (e+1)) :
    observations linearArgs s = observations linearArgs t ∧ (observations linearArgs s).length = 25 := by
  exact linearArgs_public (a.pcEq g) (a.mark.work.trans g.mark.work.symm)

theorem At.roots_path (a : w.At b s 266 e) :
    w.Parent b s (observations rootsArgs s) (execute rootsArgs s) ∧
    RootsReady w (execute rootsArgs s) e ∧
    view (execute rootsArgs s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_roots
  exact ⟨a.ready.path fragments.rootsArgsOK a.mark.pc (rootsArgs_grants),ready,mem⟩

theorem At.roots_public (a : w.At b s 266 e) (g : w.At b' t 266 e) :
    observations rootsArgs s = observations rootsArgs t ∧ (observations rootsArgs s).length = 6 := by
  exact rootsArgs_public (a.pcEq g)

theorem At.fft_path (a : w.At b s 292 e) :
    w.Parent b s (observations fftArgs s) (execute fftArgs s) ∧
    FftReady w (execute fftArgs s) e ∧
    view (execute fftArgs s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_fft
  exact ⟨a.ready.path fragments.fftArgsOK a.mark.pc (fftArgs_grants),ready,mem⟩

theorem At.fft_public (a : w.At b s 292 e) (g : w.At b' t 292 e) :
    observations fftArgs s = observations fftArgs t ∧ (observations fftArgs s).length = 6 := by
  exact fftArgs_public (a.pcEq g)

theorem At.reversal_path (a : w.At b s 318 e) :
    w.Parent b s (observations reversalArgs s) (execute reversalArgs s) ∧
    ReversalReady w (execute reversalArgs s) e ∧
    view (execute reversalArgs s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_reversal
  exact ⟨a.ready.path fragments.reversalArgsOK a.mark.pc (reversalArgs_grants),ready,mem⟩

theorem At.reversal_public (a : w.At b s 318 e) (g : w.At b' t 318 e) :
    observations reversalArgs s = observations reversalArgs t ∧ (observations reversalArgs s).length = 5 := by
  exact reversalArgs_public (a.pcEq g)

theorem At.compress_path (a : w.At b s 342 e) :
    w.Parent b s (observations compressArgs s) (execute compressArgs s) ∧
    CompressReady w (execute compressArgs s) e ∧
    view (execute compressArgs s) = view s := by
  obtain ⟨ready,mem⟩ := a.prepare_compress
  exact ⟨a.ready.path fragments.compressArgsOK a.mark.pc (compressArgs_grants),ready,mem⟩

theorem At.compress_public (a : w.At b s 342 e) (g : w.At b' t 342 e) :
    observations compressArgs s = observations compressArgs t ∧ (observations compressArgs s).length = 6 := by
  exact compressArgs_public (a.pcEq g)

end Session

end Crypto.Kzg.Fk20.RISCV64
