import Proofs.BlsFp6MulV.ARMPrepare
import Proofs.BlsFp6MulV.ARMCopy
import Proofs.BlsFp6MulV.Memory
import Proofs.BlsG1Neg.ARM64CopyTrace

namespace Crypto.BlsFp6MulV.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (Copied pairSource pairTarget)
open Crypto.BlsFp12Conjugate (Word copiedRegion copyWords)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries series_events)
open Crypto.Poly1305.ARM64 (run_append addImm)

inductive Phase where
  | high | middle | low

def Phase.setup : Phase → List Arm64.Instr
  | .high => highArgs
  | .middle => middleArgs
  | .low => lowArgs

def Phase.source (kind : Phase) (s : Arm64.State) : Word :=
  match kind with
  | .high => s.readReg64 .x20 + 96#64
  | .middle => s.readReg64 .x20
  | .low => s.sp

def Phase.target (kind : Phase) (s : Arm64.State) : Word :=
  match kind with
  | .high => s.readReg64 .x19 + 192#64
  | .middle => s.readReg64 .x19 + 96#64
  | .low => s.readReg64 .x19

def Phase.run (kind : Phase) (s : Arm64.State) : Arm64.State :=
  runDecoded (kind.setup ++ copy) s

structure Phase.Routed (kind : Phase) (s dst : Arm64.State) : Prop where
  source : pairSource dst = kind.source s
  target : pairTarget dst = kind.target s
  savedDst : dst.readReg64 .x19 = s.readReg64 .x19
  savedSrc : dst.readReg64 .x20 = s.readReg64 .x20
  stack : dst.sp = s.sp
  memory : dst.mem = s.mem
  live : dst.status = s.status
  cursor : dst.pc = s.pc + 8#64

private theorem setup_effect (kind : Phase) (s : Arm64.State) :
    kind.Routed s (runDecoded kind.setup s) := by
  cases kind <;> constructor <;>
    simp (config := {decide := true}) [Phase.setup, Phase.source, Phase.target, highArgs, middleArgs, lowArgs,
      pairSource, pairTarget, runDecoded, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]

def Phase.events (kind : Phase) (s : Arm64.State) : List InstructionObservation :=
  [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] ++
    pairEventsSeries 6 (s.pc + 8#64) s.sp (kind.source s) (kind.target s)

private theorem setup_events (kind : Phase) (s : Arm64.State) :
    decodedEvents kind.setup s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] := by
  cases kind <;>
    simp (config := {decide := true}) [Phase.setup, highArgs, middleArgs, lowArgs, decodedEvents,
      instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, BitVec.add_assoc]

structure Phase.Effect (kind : Phase) (s t : Arm64.State) : Prop where
  memory : t.mem = copyWords s.mem (kind.target s) (kind.source s) 12
  savedDst : t.readReg64 .x19 = s.readReg64 .x19
  savedSrc : t.readReg64 .x20 = s.readReg64 .x20
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + 56#64
  observed : decodedEvents (kind.setup ++ copy) s = kind.events s

theorem phase_effect (kind : Phase) (s : Arm64.State)
    (dst : (copiedRegion (kind.target s) 12).Valid)
    (src : (copiedRegion (kind.source s) 12).Valid)
    (apart : (copiedRegion (kind.target s) 12).Disjoint (copiedRegion (kind.source s) 12))
    (readable : ∀ i : Fin 12, s.mem.canRead (kind.source s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin 12, s.mem.canWrite (kind.target s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    kind.Effect s (kind.run s) := by
  let pre := runDecoded kind.setup s
  have setup : kind.Routed s pre := setup_effect kind s
  have run := copy_prefix pre (by rw [setup.target]; exact dst) (by rw [setup.source]; exact src)
    (.inr (by rw [setup.target, setup.source]; exact apart))
    (fun i => by rw [setup.memory, setup.source]; exact readable i)
    (fun i => by rw [setup.memory, setup.target]; exact writable i) 6 (by decide)
  unfold Phase.run
  rw [run_append]
  refine ⟨?_, run.dstSaved.trans setup.savedDst, run.srcSaved.trans setup.savedSrc,
    run.stack.trans setup.stack, run.live.trans setup.live, ?_, ?_⟩
  · rw [copy, run.memory, setup.memory, setup.target, setup.source]
  · rw [copy, run.pc, setup.cursor, BitVec.add_assoc]; rfl
  · have permits : WordGrants pre.mem (pairSource pre) (pairTarget pre) 12 := by
      intro i fit
      rw [setup.memory, setup.source, setup.target]
      exact ⟨readable ⟨i,fit⟩, writable ⟨i,fit⟩⟩
    have seen := series_events 6 pre permits
    change decodedEvents copy pre = pairEventsSeries 6 pre.pc pre.sp (pairSource pre) (pairTarget pre) at seen
    rw [decodedEvents_append, setup_events, show runDecoded kind.setup s = pre from rfl, seen,
      setup.cursor, setup.stack, setup.source, setup.target]
    rfl

end Crypto.BlsFp6MulV.ARM64
