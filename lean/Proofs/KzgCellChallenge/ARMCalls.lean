import Proofs.KzgCellChallenge.ARMCommitReplay
import Proofs.KzgChallenge.ARMFragments

set_option maxHeartbeats 3000000
namespace Crypto.Kzg.CellChallenge.ARM64

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Kzg.Challenge.ARM64 (replay_observes)
open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay routineImage checkStraightLine_permitted)

inductive CallSite
  | hash | digest

def CallSite.offset : CallSite → Nat
  | .hash => 304
  | .digest => 316

def CallSite.argsOffset (site : CallSite) : Nat := site.offset - 8

def CallSite.target (image : Image) : CallSite → Int
  | .hash => image.linked.shaOffset
  | .digest => image.linked.digestOffset

def CallSite.instruction (image : Image) (site : CallSite) : Instr :=
  .bl (BitVec.ofInt 64 (site.target image - (site.offset : Int)))

def CallSite.first : CallSite → Reg
  | .hash => .x21
  | .digest => .x19

def CallSite.firstDst : CallSite → Reg
  | .hash => .x0
  | .digest => .x1

def CallSite.secondDst : CallSite → Reg
  | .hash => .x1
  | .digest => .x0

def CallSite.arguments (site : CallSite) : List Instr := [move site.firstDst site.first, move site.secondDst .x24]

def CallSite.argState (site : CallSite) (s : State) : State :=
  ((s.writeReg64 site.firstDst (s.readReg64 site.first)).writeReg64 site.secondDst (s.readReg64 .x24)).setPC (s.pc + 8#64)

def CallSite.entry (site : CallSite) (image : Image) (base : Word) (s : State) : State :=
  let args := site.argState s
  (args.writeReg64 .lr (base + BitVec.ofNat 64 (site.offset + 4))).setPC
    (base + BitVec.ofInt 64 (site.target image))

theorem call_site_exact (image : Image) (site : CallSite) :
    decodeAt image site.offset = some (site.instruction image) := by
  cases image <;> cases site <;> decide +kernel

theorem arguments_exact (image : Image) (site : CallSite) :
    checkStraightLine (routineImage (chunks image)) site.argsOffset site.arguments = true := by
  cases image <;> cases site <;> decide +kernel

set_option maxRecDepth 8192 in
theorem argument_effect (site : CallSite) (s : State) :
    runDecoded site.arguments s = site.argState s := by
  cases site <;>
    simp (config := {decide := true}) [CallSite.arguments, CallSite.argState, CallSite.first, CallSite.firstDst, CallSite.secondDst, move, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]
  all_goals funext r
  all_goals by_cases h0 : r = 0#5 <;> by_cases h1 : r = 1#5 <;> simp_all (config := {decide := true})

theorem call_effect (image : Image) (base : Word) (site : CallSite) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.argsOffset) :
    Crypto.ChaCha20.ARM64.execute (site.instruction image) (site.argState s) = site.entry image base s := by
  have offset : site.argsOffset + 8 = site.offset := by cases site <;> decide
  have atSite : (site.argState s).pc = base + BitVec.ofNat 64 site.offset := by
    change s.pc + 8#64 = _
    rw [← offset, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have link : (site.argState s).pc + 4#64 = base + BitVec.ofNat 64 (site.offset + 4) := by
    rw [atSite, BitVec.ofNat_add, BitVec.add_assoc]
  have target : (site.argState s).pc + BitVec.ofInt 64 (site.target image - (site.offset : Int)) =
      base + BitVec.ofInt 64 (site.target image) := by
    rw [atSite, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    rw [show (site.offset : Int) + (site.target image - (site.offset : Int)) = site.target image by omega]
  change ((site.argState s).writeReg64 .lr ((site.argState s).pc + 4#64)).setPC _ = _
  rw [link, target]
  rfl

def callEvents (site : CallSite) (image : Image) (s : State) : List InstructionObservation :=
  decodedEvents site.arguments s ++ [instructionObservation (site.instruction image) (site.argState s)]

theorem wrapper_call {image : Image} {base : Word} (site : CallSite) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.argsOffset)
    (loaded : (text image base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, LinkedExecution (text image base) s events (site.entry image base s) ∧ events = callEvents site image s := by
  have code : (routineImage (chunks image) base).CodeLoaded s.mem := by
    rw [chunk_code]; exact loaded
  have awake : (runDecoded site.arguments s).status = .Running := by rw [argument_effect]; exact live
  have checked := arguments_exact image site
  obtain ⟨args, path⟩ := fragment_replay checked pc code awake
  rw [chunk_code] at path
  have grant := checkStraightLine_permitted checked
  have steps := replay_linked (imageAt := text image base) (routine := Routine.wrapper) path grant
  have jump := call_effect image base site s pc
  rw [argument_effect] at steps
  let mid := site.argState s
  have atSite : mid.pc = base + BitVec.ofNat 64 site.offset := by
    change s.pc + 8#64 = _
    rw [pc, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add,
      show site.argsOffset + 8 = site.offset by cases site <;> decide]
  have small : site.offset < 2 ^ 64 := by cases site <;> decide
  have exactFetch : (text image base .wrapper).fetch mid.pc = some (site.instruction image) := by
    change (((text image base .wrapper).readWordOff (mid.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact call_site_exact image site
  have fetched := loaded_fetch_of_fetch (steps.keeps_code loaded) exactFetch
  have callPath : LinkedExecution (text image base) mid [instructionObservation (site.instruction image) mid]
      (site.entry image base s) :=
    jump ▸ LinkedExecution.step (imageAt := text image base) (routine := Routine.wrapper)
      (.call _) (show mid.status = .Running from live) exactFetch fetched
      (.nil _ ((congrArg State.status jump).trans live))
  exact ⟨_, steps.append callPath, by rw [replay_observes path]; rfl⟩

end Crypto.Kzg.CellChallenge.ARM64
