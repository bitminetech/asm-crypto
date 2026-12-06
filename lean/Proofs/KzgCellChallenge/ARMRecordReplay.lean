import Proofs.KzgCellChallenge.ARMRecordBody
import Proofs.KzgCellChallenge.ARMCellCopyReplay
import Proofs.HMACSHA256.ARM64StraightTrace
import Proofs.KzgChallenge.ARMFragments

namespace Crypto.Kzg.CellChallenge.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Kzg.Challenge.ARM64 (replay_observes)
open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay routineImage checkStraightLine_permitted run_append)

inductive RecordFragment
  | begin | guard | indices | proofLoad | proofTail

def RecordFragment.offset : RecordFragment → Nat
  | .begin => 180
  | .guard => 184
  | .indices => 192
  | .proofLoad => 248
  | .proofTail => 260

def RecordFragment.ops : RecordFragment → List Instr
  | .begin => [.moveWide .W64 .MOVZ .x25 0 0]
  | .guard => test .cells
  | .indices => cellStartCode
  | .proofLoad => loadProof
  | .proofTail => copyFixed48 ++ advance .cells

theorem record_checked (image : Image) (f : RecordFragment) :
    checkStraightLine (routineImage (chunks image)) f.offset f.ops = true := by
  cases image <;> cases f <;> decide +kernel

theorem record_replay {image : Image} {base : Word} (f : RecordFragment) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 f.offset)
    (loaded : (text image base .wrapper).CodeLoaded s.mem)
    (awake : (runDecoded f.ops s).status = .Running) :
    ∃ events, LinkedExecution (text image base) s events (runDecoded f.ops s) ∧
      (text image base .wrapper).CodeLoaded (runDecoded f.ops s).mem ∧ events = decodedEvents f.ops s := by
  have code : (routineImage (chunks image) base).CodeLoaded s.mem := by rw [chunk_code]; exact loaded
  have checked := record_checked image f
  obtain ⟨events, path⟩ := fragment_replay checked pc code awake
  rw [chunk_code] at path
  have admitted := checkStraightLine_permitted checked
  exact ⟨events, replay_linked (routine := Routine.wrapper) path admitted, path.keeps_code admitted loaded, replay_observes path⟩

def recordBodyEvents (s : State) : List InstructionObservation :=
  decodedEvents cellStartCode s ++ payloadEvents (afterIndices s) 128 ++
    decodedEvents loadProof (afterPayload s) ++ decodedEvents (RecordFragment.ops .proofTail) (afterProofLoad s)

set_option maxRecDepth 8192 in
theorem record_body_path {image : Image} {base : Word} {c : Invocation image base}
    {i : Fin c.args.entries.size} {s : State} (ready : RecordReady c i s)
    (pc : s.pc = base + 192#64) (loaded : (text image base .wrapper).CodeLoaded s.mem)
    (awake : s.status = .Running) :
    ∃ events, LinkedExecution (text image base) s events (afterRecord s) ∧
      (text image base .wrapper).CodeLoaded (afterRecord s).mem ∧ events = recordBodyEvents s := by
  have complete := complete_record ready
  obtain ⟨first, indices, aLoad, aEvents⟩ := record_replay (image := image) (base := base) .indices s pc loaded
    (complete.indicesStatus.trans awake)
  have pairPC : (afterIndices s).pc = base + 232#64 := by
    rw [complete.indicesPC, pc]
    bv_omega
  obtain ⟨second, payload, bLoad, bEvents⟩ := payload_replay pairPC aLoad (complete.indicesStatus.trans awake)
    complete.copyCount complete.copyGrants 128 (by decide)
  have proofPC : (afterPayload s).pc = base + 248#64 := by
    rw [complete.payloadPC, pc]
    bv_omega
  obtain ⟨third, address, dLoad, dEvents⟩ := record_replay .proofLoad (afterPayload s) proofPC bLoad
    (complete.proofLoadStatus.trans awake)
  have tailPC : (afterProofLoad s).pc = base + 260#64 := by
    rw [complete.proofLoadPC, pc]
    bv_omega
  have tailRun : runDecoded (RecordFragment.ops .proofTail) (afterProofLoad s) = afterRecord s := by
    simp only [RecordFragment.ops, run_append]
    rfl
  obtain ⟨last, tail, checked, eEvents⟩ := record_replay .proofTail (afterProofLoad s) tailPC dLoad
    (tailRun ▸ complete.live.trans awake)
  rw [tailRun] at tail checked
  exact ⟨first ++ second ++ third ++ last, ((indices.append payload).append address).append tail, checked, by rw [aEvents, bEvents, dEvents, eEvents]; rfl⟩

theorem initialize_record_loop (s : State) :
    let out := runDecoded (RecordFragment.ops .begin) s
    out.pc = s.pc + 4#64 ∧ out.readReg64 .x25 = 0#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧
      out.status = s.status ∧ ∀ r, r ≠ Reg.x25 → out.readReg64 r = s.readReg64 r := by
  simp [RecordFragment.ops, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.advancePC,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  intro r other
  cases r <;> simp_all [Arm64.Reg.x25]

end Crypto.Kzg.CellChallenge.ARM64
