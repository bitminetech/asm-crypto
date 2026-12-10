import Proofs.BlsFpSqrt.X86StandardSquareCall
import Proofs.BlsFpSqrt.X86StandardSquareADXCall
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16000
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

theorem square_image {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    Crypto.X86_64.FieldReplay.loaded (imageInstructions fast .multiply) (multiplyAt fast base) (squareEntry fast base s) := by
  intro offset fits
  have member := Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeValid .multiply) offset fits
  have away : ¬ (frame c.cpu).Contains (multiplyAt fast base + BitVec.ofNat 64 offset) := by
    intro stack
    exact c.exclusiveShared _ (.inl stack) (.inl ⟨.multiply, member⟩)
  change UInt8.ofBitVec ((squareEntry fast base s).mem.read (multiplyAt fast base + BitVec.ofNat 64 offset)) = _
  rw [square_entry_unchanged p _ (fun link => away (inner_in_frame c link)), p.unchanged _ away]
  exact c.loaded .multiply offset fits

set_option maxHeartbeats 3000000 in
theorem square_run {base : Val} {c : Invocation false base} {s : Cpu} (p : Powered c s) :
    ∃ out events answer,
      Crypto.BlsFpMul.X86_64.StandardCall.Replay (multiplyAt false base) (squareAuthority c s) (squareEntry false base s)
        Crypto.BlsFpMul.X86_64.StandardCall.stagedCode events out ∧
      Crypto.BlsFpMul.X86_64.StandardCall.NativeResult (squareEntry false base s) out answer := by
  have code : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt false base) (squareEntry false base s) := by
    simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.StandardCall.loaded] using square_image p
  let inv := squareInvocation p code
  let out := execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode inv.cpu
  have result := Crypto.BlsFpMul.X86_64.StandardCall.native_result inv.cpu (multiplyAt false base) inv.inputs inv.stackExtent inv.resultExtent inv.stackResult inv.returnCanonical
  have site : inv.cpu.rip = multiplyAt false base + BitVec.ofNat 64 0 := by simpa using inv.pc
  obtain ⟨events, path⟩ := Crypto.BlsFpMul.X86_64.StandardCall.fragment_replay Crypto.BlsFpMul.X86_64.StandardCall.image_checked site inv.code inv.codeRights
    (Crypto.BlsFpMul.X86_64.StandardCall.call_grants inv.inputs inv.dataRights) result.live
  exact ⟨out, events, _, path, result⟩

set_option maxHeartbeats 3000000 in
theorem square_adx_run {base : Val} {c : Invocation true base} {s : Cpu} (p : Powered c s) :
    ∃ out events answer,
      Crypto.BlsFpMul.X86_64.ADX.Replay (multiplyAt true base) (squareADXAuthority c s) (squareEntry true base s)
        Crypto.BlsFpMul.X86_64.ADX.stagedCode events out ∧
      Crypto.BlsFpMul.X86_64.ADX.NativeResult (squareEntry true base s) out answer := by
  have code : Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyAt true base) (squareEntry true base s) := by
    simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.ADX.loaded] using square_image p
  let inv := squareADXInvocation p code
  let out := execute Crypto.BlsFpMul.X86_64.ADX.stagedCode inv.cpu
  have result := Crypto.BlsFpMul.X86_64.ADX.native_result inv.cpu (multiplyAt true base) inv.inputs inv.stackExtent inv.resultExtent inv.stackResult inv.returnCanonical
  have site : inv.cpu.rip = multiplyAt true base + BitVec.ofNat 64 0 := by simpa using inv.pc
  obtain ⟨events, path⟩ := Crypto.BlsFpMul.X86_64.ADX.fragment_replay Crypto.BlsFpMul.X86_64.ADX.image_checked site inv.code inv.codeRights
    (Crypto.BlsFpMul.X86_64.ADX.call_grants inv.inputs inv.dataRights) result.live
  exact ⟨out, events, _, path, result⟩
end Crypto.BlsFpSqrt.X86_64.Standard
