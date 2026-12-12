import Proofs.Ed25519PointDecode.ARM64FieldArguments
import Proofs.Ed25519PointDecode.ARM64FPCRCode
import Models.ARM64CallFrame

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar scalarFPCRNeutral scalarOfFetch)
abbrev FramedCPU := Crypto.ARM64.CallFrame.State

inductive FramedReplay (image : Program) :
    FramedCPU → List Instr → List InstructionObservation → FramedCPU → Prop where
  | nil (s : FramedCPU) (live : s.cpu.status = .Running) : FramedReplay image s [] [] s
  | step {s out : FramedCPU} {op : Instr} {code : List Instr} {events : List InstructionObservation}
      (live : s.cpu.status = .Running)
      (declared : image.fetch s.cpu.pc = some op)
      (fetched : image.fetchMem s.cpu.mem s.cpu.pc = some op)
      (neutral : scalarFPCRNeutral op = true)
      (tail : FramedReplay image ⟨execute op s.cpu, s.fpcr⟩ code events out) :
    FramedReplay image s (op :: code) (instructionObservation op s.cpu :: events) out

theorem FramedReplay.frames {image : Program} {s out : FramedCPU}
    {code : List Instr} {events : List InstructionObservation}
    (ran : FramedReplay image s code events out) : out.fpcr = s.fpcr := by
  induction ran with
  | nil => rfl
  | step _ _ _ _ _ ih => exact ih

theorem FramedReplay.count {image : Program} {s out : FramedCPU}
    {code : List Instr} {events : List InstructionObservation}
    (ran : FramedReplay image s code events out) : events.length = code.length := by
  induction ran with
  | nil => rfl
  | step _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem framedReplay {image : Program} {s out : State} {code : List Instr}
    {events : List InstructionObservation} (ran : Replay image s code events out)
    (scalar : allFetchesScalar image = true) (fpcr : BitVec 32) :
    FramedReplay image ⟨s, fpcr⟩ code events ⟨out, fpcr⟩ := by
  induction ran with
  | nil s live => exact .nil _ live
  | step live declared fetched _ ih => exact .step live declared fetched (scalarOfFetch scalar declared) ih

theorem fieldStage_framed (i : Fin fieldStages.size) (base : BitVec 64) (s : FramedCPU)
    (pc : s.cpu.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (loaded : (program base).CodeLoaded s.cpu.mem) (live : s.cpu.status = .Running) :
    let stage := stageAt i
    let code := stage.arguments ++ [stage.callInstruction]
    let entered := runDecoded code s.cpu
    ∃ events, FramedReplay (program base) s code events ⟨entered, s.fpcr⟩ ∧
      FieldCallEntry base stage s.cpu entered := by
  cases s with
  | mk cpu fpcr =>
    obtain ⟨events, ran, result⟩ := fieldStage_replays i base cpu pc loaded live
    exact ⟨events, framedReplay ran (decoderAllScalar base) fpcr, result⟩

end Crypto.Ed25519.PointDecode.ARM64
