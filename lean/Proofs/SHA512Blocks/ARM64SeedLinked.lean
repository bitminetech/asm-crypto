import Proofs.SHA512Blocks.ARM64SeedWrapper
import Proofs.Ed25519PublicKey.ARM64LinkedCore

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (FinalReplay wrapperInitSite)
open Crypto.Ed25519.PublicKey.ARM64 (linkedInstruction LinkedPath LinkedReplay)

private theorem linkedForms {code : List Arm64.Instr} (localForms : code.all localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i member
  simp [linkedInstruction, List.all_eq_true.mp localForms i member]

private theorem linkedReplay {bytes : List (Array UInt8)} {base : Word} {s t : Arm64.State}
    (path : FinalReplay bytes base s t) : LinkedPath s t := by
  obtain ⟨_, _, native, forms⟩ := path
  exact LinkedPath.from native (linkedForms forms)

set_option maxRecDepth 8192 in
theorem FixedFinalPath.linked {base : Word} {s : Arm64.State} (path : FixedFinalPath base s) :
    LinkedPath s (returnedSeed s) := by
  obtain ⟨_, dispatch⟩ := path.call
  obtain ⟨_, _, body, forms⟩ := path.compression
  have call : LinkedPath _ _ := LinkedPath.from dispatch (by decide +kernel)
  have compressor : LinkedPath _ _ := LinkedPath.from body (linkedForms forms)
  exact (linkedReplay path.prepare).trans (call.trans (compressor.trans (linkedReplay path.digestAndReturn)))

set_option maxRecDepth 8192 in
theorem FixedWrapperPath.linked {base : Word} {s : Arm64.State} (path : FixedWrapperPath base s) :
    LinkedPath s (wrapperDone s) := by
  have openSHA := (linkedReplay path.start).trans (LinkedPath.from path.callInit (by decide +kernel))
  obtain ⟨_, init⟩ := path.init
  have initSHA := openSHA.trans (LinkedPath.from init (by decide +kernel))
  have updateSHA := initSHA.trans ((linkedReplay path.prepareUpdate).trans
    ((LinkedPath.from path.callUpdate (by decide +kernel)).trans (linkedReplay path.update)))
  have closeSHA := updateSHA.trans ((linkedReplay path.prepareFinal).trans
    ((LinkedPath.from path.callFinal (by decide +kernel)).trans path.finalize.linked))
  exact closeSHA.trans (linkedReplay path.finish)

end Crypto.SHA512Blocks.ARM64.Caller
