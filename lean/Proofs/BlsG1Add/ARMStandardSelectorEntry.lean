import Proofs.BlsG1Add.ARMStandardSelectorPath
import Proofs.BlsG1Add.ARMSelectCode

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

def selectorBody (s : State) := runDecoded selectorEntryCode s

structure SelectorEntry (s t : State) : Prop where
  first : t.readReg64 .x0 = s.readReg64 .x0
  second : t.readReg64 .x1 = s.readReg64 .x1
  work : t.readReg64 .x3 = s.readReg64 .x2
  dst : t.readReg64 .x2 = s.readReg64 .x2+576#64
  memory : t.mem = s.mem
  pc : t.pc = s.pc+8#64
  sp : t.sp = s.sp
  link : t.readReg64 .lr = s.readReg64 .lr
  live : t.status = s.status

theorem selector_entry (s : State) : SelectorEntry s (selectorBody s) := by
  constructor <;> simp (config := {decide := true}) [selectorBody,selectorEntryCode,
    Crypto.Poly1305.ARM64.addImm,Crypto.BlsFp12Conjugate.ARM64.move,runDecoded,Arm64.execInstWithSvc,
    Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,
    Arm64.shift64,State.writeReg,State.writeReg64,State.readReg,State.readReg64,State.advancePC,
    Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc,addWithCarry64_add]

theorem selector_entry_frame (s : State) : RegisterFrame (fun i => decide (18 ≤ i)) s (selectorBody s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem selector_entry_path {base : Word} {s : State}
    (pc : s.pc = selectorBase base) (live : s.status = .Running)
    (loaded : (Image.selector.program base).CodeLoaded s.mem) :
    FamilyPath base s (decodedEvents selectorEntryCode s) (selectorBody s) := by
  have checked : checkStraightLine selectProgram 0 selectorEntryCode = true := by decide +kernel
  have here : s.pc = selectorBase base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨_,walk⟩ := fragment_replay checked here loaded ((selector_entry s).live.trans live)
  rw [← walk.decoded_events]
  exact to_family_path (replay_linked (routine := .selector) walk (checkStraightLine_permitted checked))

theorem selector_entry_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents selectorEntryCode s = decodedEvents selectorEntryCode t := by
  change [(⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩ : InstructionObservation),
      ⟨s.pc+4#64,s.pc+4#64+4#64,s.sp,s.sp,[]⟩] =
    [⟨t.pc,t.pc+4#64,t.sp,t.sp,[]⟩,⟨t.pc+4#64,t.pc+4#64+4#64,t.sp,t.sp,[]⟩]
  rw [pc,sp]

end Crypto.BlsG1Add.Standard.ARM64
