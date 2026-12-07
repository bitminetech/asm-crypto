import Proofs.Ed25519PublicKey.ARM64ReboundRootFrame
import Proofs.Ed25519PublicKey.ARM64MulBoundaryTrace
import Proofs.Ed25519PublicKey.ARM64EncoderTrace

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

private theorem sameEncodeArguments {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents publicKeyEncodeArgs s = decodedEvents publicKeyEncodeArgs t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
      ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem siteEffect (s : Arm64.State) :
    (rootEncodeSite s).pc = s.pc + 8#64 ∧ (rootEncodeSite s).sp = s.sp ∧
      (rootEncodeSite s).status = s.status := by
  refine ⟨?_, rfl, rfl⟩
  change s.pc + 4#64 + 4#64 = s.pc + 8#64
  rw [BitVec.add_assoc]
  rfl

private theorem sameEncodeBranch {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.bl (3792#64 - 72#64)) s =
    instructionObservation (.bl (3792#64 - 72#64)) t := by
  change (⟨s.pc, s.pc + (3792#64 - 72#64), s.sp, s.sp, []⟩ : InstructionObservation) = _
  rw [pc, sp]
  rfl

private theorem rootEncodeObserved {base : Word} {s : Arm64.State}
    (pc : s.pc = base + 64#64) (live : s.status = .Running)
    (image : (publicKeyProgram base).CodeLoaded s.mem) :
    LinkedReplay s (decodedEvents publicKeyEncodeArgs s ++
      [instructionObservation (.bl (3792#64 - 72#64)) (rootEncodeSite s)]) (rootEncodeEntry s) := by
  obtain ⟨_, raw⟩ := fragment_replay publicKey_decodes.2.2.2.2.2.1 pc image live
  have setup := LinkedReplay.from raw (localLinked (checkStraightLine_permitted publicKey_decodes.2.2.2.2.2.1))
  have site := siteEffect s
  have callPC : (rootEncodeSite s).pc = base + 72#64 := by
    rw [site.1, pc, BitVec.add_assoc]
    rfl
  have alive := site.2.2.trans live
  have call := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base (rootEncodeSite s) 72
    (3792#64 - 72#64) (by decide) publicKey_decodes.2.2.2.2.2.2.1 callPC (setup.keepsCode image) alive
  have linked := LinkedReplay.from call
    (show [Arm64.Instr.bl (3792#64 - 72#64)].all linkedInstruction = true by decide +kernel)
  exact (raw.decoded_events ▸ setup).append linked

theorem reboundEncodeHandoff_matched {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 64#64) (pcT : t.pc = base + 64#64)
    (sp : s.sp = t.sp) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : (publicKeyProgram base).CodeLoaded s.mem) (codeT : (publicKeyProgram base).CodeLoaded t.mem) :
    ∃ trace, LinkedReplay s trace (rootEncodeEntry s) ∧ LinkedReplay t trace (rootEncodeEntry t) ∧
      trace.length = 3 := by
  have pc := pcS.trans pcT.symm
  have first := sameEncodeArguments pc sp
  have sitePC := (siteEffect s).1.trans ((congrArg (· + 8#64) pc).trans (siteEffect t).1.symm)
  have siteSP := (siteEffect s).2.1.trans (sp.trans (siteEffect t).2.1.symm)
  have events := congrArg₂ List.append first (congrArg (fun e => [e]) (sameEncodeBranch sitePC siteSP))
  refine ⟨_, rootEncodeObserved pcS liveS codeS,
    Eq.mpr (congrArg (fun es => LinkedReplay t es (rootEncodeEntry t)) events) (rootEncodeObserved pcT liveT codeT), ?_⟩
  simp only [List.length_append, decodedEvents_length, List.length_singleton]
  rfl

end Crypto.Ed25519.PublicKey.ARM64.Rebound
