import Proofs.Ed25519PublicKey.ARM64PublicKeyEntry
import Proofs.Ed25519PublicKey.ARM64LinkedPath
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
def publicKeyEntryEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents publicKeySave s ++
    decodedEvents publicKeyExpandArgs (publicKeySaved s) ++
      [instructionObservation (.bl (832#64 - 44#64)) (publicKeyExpandSite s)]



set_option maxRecDepth 8192 in
theorem publicKey_linkedEntryEventsFromCaller {windows : Bool} {base : Word} {s : Arm64.State}
    (pc : s.pc = base) (running : s.status = .Running)
    (text : (publicKeyProgram base).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (available : 1504 ≤ s.sp.toNat)
    (readable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (writable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true) :
    LinkedReplay s (publicKeyEntryEvents s) (publicKeyExpandEntry s) ∧ (publicKeyExpandEntry s).pc = base + 832#64 ∧
      (publicKeyExpandEntry s).status = .Running := by
  obtain ⟨savePC, saveLive, sitePC, siteLive, entryPC, entryLive⟩ :=
    publicKey_entryCursor windows base s pc running aligned frameAligned available readable stable writable
  have d := publicKey_decodes
  obtain ⟨_, save⟩ :=
    fragment_replay d.1 (by simpa using pc) text saveLive
  have saveForms := checkStraightLine_permitted d.1
  have afterSave := save.keeps_code saveForms text
  obtain ⟨_, args⟩ := fragment_replay d.2.1 savePC afterSave siteLive
  have argForms := checkStraightLine_permitted d.2.1
  have callCode := args.keeps_code argForms afterSave
  have branch := linkedBranch_replays Crypto.Ed25519PublicKeyImage.ARM64.public_key base
    (publicKeyExpandSite s) 44 (832#64 - 44#64) (by decide) d.2.2.1
    sitePC callCode siteLive
  have forms : ([Arm64.Instr.bl (832#64 - 44#64)] : List Arm64.Instr).all linkedInstruction = true := by
    decide +kernel
  have allowed {code : List Arm64.Instr} (allLocal : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
      code.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i h
    simp [linkedInstruction, List.all_eq_true.mp allLocal i h]
  have first := LinkedReplay.from save (allowed saveForms)
  have second := LinkedReplay.from args (allowed argForms)
  have third := LinkedReplay.from branch forms
  have firstEvents := save.decoded_events
  have argEvents := args.decoded_events
  refine ⟨?_, entryPC, entryLive⟩
  unfold publicKeyEntryEvents
  rw [← firstEvents, ← argEvents]
  exact (first.append second).append third

end Crypto.Ed25519.PublicKey.ARM64
