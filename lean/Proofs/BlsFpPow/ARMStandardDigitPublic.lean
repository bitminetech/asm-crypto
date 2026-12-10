import Proofs.BlsFpPow.ARMStandardDigitPath
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.BlsFpPow.ARM64.Standard

open Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters public_transfer)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Kzg.FrInverse.ARM64 (fetchWord)

structure DigitPublic (s t : State) (i : Fin 96) : Prop where
  stack : s.sp = t.sp
  pointer : s.readReg64 .x20 = t.readReg64 .x20
  first : s.readReg64 .x21 = BitVec.ofNat 64 i.val
  second : t.readReg64 .x21 = BitVec.ofNat 64 i.val

private theorem straight_observation {s t : State} (op : Instr) (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (one : (execute op s).pc = s.pc + 4#64) (two : (execute op t).pc = t.pc + 4#64)
    (stackS : (execute op s).sp = s.sp) (stackT : (execute op t).sp = t.sp)
    (noDataS : dataAccesses op s = []) (noDataT : dataAccesses op t = []) :
    instructionObservation op s = instructionObservation op t := by
  change (⟨s.pc, (execute op s).pc, s.sp, (execute op s).sp, dataAccesses op s⟩ : InstructionObservation) =
    ⟨t.pc, (execute op t).pc, t.sp, (execute op t).sp, dataAccesses op t⟩
  rw [one, two, stackS, stackT, noDataS, noDataT, pc, stack]

private theorem test_observation (site : DigitSite) {s t : State} (value : Nat)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (zeroS : s.pstate.z = (value == 0))
    (zeroT : t.pstate.z = (value == 0)) : instructionObservation site.test s = instructionObservation site.test t := by
  change (⟨s.pc, (execute site.test s).pc, s.sp, (execute site.test s).sp, dataAccesses site.test s⟩ : InstructionObservation) =
    ⟨t.pc, (execute site.test t).pc, t.sp, (execute site.test t).sp, dataAccesses site.test t⟩
  cases site with
  | scan =>
    simp only [DigitSite.test, scan_branch s value zeroS, scan_branch t value zeroT]
    by_cases zero : value = 0 <;> simp [zero, pc, stack, State.advancePC, State.setPC, scanTest, dataAccesses]
  | round =>
    change (⟨s.pc, (if s.pstate.z then s.setPC (s.pc + 64#64) else s.advancePC).pc, s.sp, (if s.pstate.z then s.setPC (s.pc + 64#64) else s.advancePC).sp, []⟩ : InstructionObservation) =
      ⟨t.pc, (if t.pstate.z then t.setPC (t.pc + 64#64) else t.advancePC).pc, t.sp, (if t.pstate.z then t.setPC (t.pc + 64#64) else t.advancePC).sp, []⟩
    rw [zeroS, zeroT]
    by_cases zero : value = 0 <;> simp [zero, pc, stack, State.advancePC, State.setPC, DigitSite.test, execute, execInstWithSvc, dataAccesses]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem DigitSite.public_events (site : DigitSite) {s t : State} (e : Nat) (i : Fin 96)
    (pc : s.pc = t.pc) (shared : DigitPublic s t i) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (readS : s.mem.canRead (exponentAddress s i.val) 8 = true)
    (readT : t.mem.canRead (exponentAddress t i.val) 8 = true)
    (wordS : s.mem.read64 (exponentAddress s i.val) = exponentWord e (i.val / 16))
    (wordT : t.mem.read64 (exponentAddress t i.val) = exponentWord e (i.val / 16)) :
    decodedEvents (inspect ++ [site.test]) s = decodedEvents (inspect ++ [site.test]) t := by
  let chosenS := execute selectWord s
  let chosenT := execute selectWord t
  let loadedS := execute fetchWord chosenS
  let loadedT := execute fetchWord chosenT
  let scaledS := execute scaleIndex loadedS
  let scaledT := execute scaleIndex loadedT
  let shiftedS := execute shiftWord scaledS
  let shiftedT := execute shiftWord scaledT
  let inspectedS := execute maskDigit shiftedS
  let inspectedT := execute maskDigit shiftedT
  have effectS : Inspected s inspectedS (digit e i.val) := inspect_effect s e i shared.first readS wordS
  have effectT : Inspected t inspectedT (digit e i.val) := inspect_effect t e i shared.second readT wordT
  have select_status (u : State) : (execute selectWord u).status = u.status := rfl
  have shift_status (u : State) : (execute maskDigit (execute shiftWord (execute scaleIndex u))).status = u.status := rfl
  have selected : PublicRegisters [20#5, 21#5] s t := by
    refine ⟨pc, shared.stack, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact shared.pointer
    · exact shared.first.trans shared.second.symm
  obtain ⟨first, addressing, _⟩ := public_transfer (i := selectWord) (outputs := [9#5, 20#5]) (tail := [])
    selected (by intro h; contradiction) (by decide +kernel) ((select_status s).trans liveS) ((select_status t).trans liveT)
  have loadedLiveS : loadedS.status = .Running := (shift_status loadedS).symm.trans (effectS.state.trans liveS)
  have loadedLiveT : loadedT.status = .Running := (shift_status loadedT).symm.trans (effectT.state.trans liveT)
  obtain ⟨second, loaded, _⟩ := public_transfer (i := fetchWord) (outputs := []) (tail := [])
    addressing (by intro h; contradiction) (by decide +kernel) loadedLiveS loadedLiveT
  have third := straight_observation scaleIndex loaded.pc loaded.stack rfl rfl rfl rfl rfl rfl
  have fourth := straight_observation shiftWord
    (congrArg InstructionObservation.nextPC third) (congrArg InstructionObservation.nextSP third) rfl rfl rfl rfl rfl rfl
  have fifth := straight_observation maskDigit
    (congrArg InstructionObservation.nextPC fourth) (congrArg InstructionObservation.nextSP fourth) rfl rfl rfl rfl rfl rfl
  have sixth := test_observation site _ (congrArg InstructionObservation.nextPC fifth)
    (congrArg InstructionObservation.nextSP fifth) effectS.zero effectT.zero
  change instructionObservation fetchWord chosenS = instructionObservation fetchWord chosenT at second
  change instructionObservation scaleIndex loadedS = instructionObservation scaleIndex loadedT at third
  change instructionObservation shiftWord scaledS = instructionObservation shiftWord scaledT at fourth
  change instructionObservation maskDigit shiftedS = instructionObservation maskDigit shiftedT at fifth
  change instructionObservation site.test inspectedS = instructionObservation site.test inspectedT at sixth
  change [instructionObservation selectWord s, instructionObservation fetchWord chosenS,
    instructionObservation scaleIndex loadedS, instructionObservation shiftWord scaledS,
    instructionObservation maskDigit shiftedS, instructionObservation site.test inspectedS] =
    [instructionObservation selectWord t, instructionObservation fetchWord chosenT,
      instructionObservation scaleIndex loadedT, instructionObservation shiftWord scaledT,
      instructionObservation maskDigit shiftedT, instructionObservation site.test inspectedT]
  rw [first, second, third, fourth, fifth, sixth]

theorem DigitSite.paired (site : DigitSite) {base : Word} {s t : State} (e : Nat) (i : Fin 96)
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (shared : DigitPublic s t i) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (readS : s.mem.canRead (exponentAddress s i.val) 8 = true)
    (readT : t.mem.canRead (exponentAddress t i.val) 8 = true)
    (wordS : s.mem.read64 (exponentAddress s i.val) = exponentWord e (i.val / 16))
    (wordT : t.mem.read64 (exponentAddress t i.val) = exponentWord e (i.val / 16)) :
    ∃ events, events.length = 6 ∧ LinkedExecution (imageAt base) s events (execute site.test (runDecoded inspect s)) ∧
      LinkedExecution (imageAt base) t events (execute site.test (runDecoded inspect t)) := by
  have pathS := (site.path_observed e i pcS codeS liveS shared.first readS wordS).1
  have pathT := (site.path_observed e i pcT codeT liveT shared.second readT wordT).1
  have trace := site.public_events e i (pcS.trans pcT.symm) shared liveS liveT readS readT wordS wordT
  have length : (decodedEvents (inspect ++ [site.test]) s).length = 6 := by
    rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  exact ⟨_, length, pathS, trace.symm ▸ pathT⟩

end Crypto.BlsFpPow.ARM64.Standard
