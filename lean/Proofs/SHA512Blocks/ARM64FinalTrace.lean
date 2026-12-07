import Proofs.SHA512Blocks.ARM64FinalHandoff
import Proofs.SHA512Block.ARM64SeedPadTrace
import Proofs.SHA512Block.ARM64SeedDigestTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public replay_public)
open Crypto.ARM64.Imported (instructionObservation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.final

set_option maxRecDepth 8192 in
theorem padding_public {base : Word} {s t : Arm64.State}
    (a : SeedPadPlacement s) (b : SeedPadPlacement t)
    (pcS : s.pc = base + 40#64) (pcT : t.pc = base + 40#64)
    (textS : (final base).CodeLoaded s.mem) (textT : (final base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running) (sp : s.sp = t.sp)
    (ctx : s.readReg64 .x19 = t.readReg64 .x19) (buffer : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ e, Replay (final base) s seedPadTraceCode e (finalPadLength s) ∧
      Replay (final base) t seedPadTraceCode e (finalPadLength t) :=
  seedPad_tracePublic_at (bytes := bytes) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) a b pcS pcT textS textT aliveS aliveT sp ctx buffer

set_option maxRecDepth 8192 in
theorem shortEntry_public {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 152#64) (pcT : t.pc = base + 152#64)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (textS : (final base).CodeLoaded s.mem) (textT : (final base).CodeLoaded t.mem) :
    ∃ e, Replay (final base) s (shortArgs ++ [shortBranch]) e (shortEntry s) ∧
      Replay (final base) t (shortArgs ++ [shortBranch]) e (shortEntry t) := by
  obtain ⟨e, prefixS, callS⟩ := shortEntry_replay pcS liveS textS
  obtain ⟨f, prefixT, callT⟩ := shortEntry_replay pcT liveT textT
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, by simp⟩
  have same := replay_public prefixS prefixT known (by intro impossible; contradiction) (by decide +kernel)
  have branch : instructionObservation shortBranch (shortCall s) =
      instructionObservation shortBranch (shortCall t) := call_observation_public _ same.2.pc same.2.stack
  exact ⟨_, prefixS.append callS, (same.1.symm ▸ prefixT).append (branch.symm ▸ callT)⟩

set_option maxRecDepth 8192 in
theorem digest_public {base : Word} {s t : Arm64.State} (a : DigestOutputGrant s) (b : DigestOutputGrant t)
    (pcS : s.pc = base + 172#64) (pcT : t.pc = base + 172#64)
    (textS : (final base).CodeLoaded s.mem) (textT : (final base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x19 = t.readReg64 .x19) (dst : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ e, Replay (final base) s (digestLoopCode 8) e (emitDigest s 8) ∧
      Replay (final base) t (digestLoopCode 8) e (emitDigest t 8) :=
  digestLoop_tracePublic_at (bytes := bytes) (by decide +kernel) a b pcS pcT textS textT aliveS aliveT sp src dst 8 (by decide)

end Crypto.SHA512Blocks.ARM64.Caller
