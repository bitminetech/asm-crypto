import Proofs.BlsG2Mul.ARMInspectReplay
import Proofs.BlsG2Mul.ARMSelectReplay
import Proofs.BlsG2Mul.ARMSelectPoint

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.BlsG1Mul.ARM64 (Inspected)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def examined (s : State) := runDecoded examineBit s
def prepared (s : State) := runDecoded setupCode (examined s)
def chosen (s : State) := selectSteps (prepared s) 36

def chosenEvents (s : State) : List InstructionObservation :=
  (decodedEvents examineBit s ++ decodedEvents setupCode (examined s)) ++ selectEvents (prepared s) 36

def scalarBit (s : State) (i : Fin 256) : Bool :=
  (readLimbs s.mem (s.readReg64 .x22)).value.testBit i.val

structure Selection (s out : State) (i : Fin 256) : Prop where
  pc : out.pc = s.pc + 56#64
  stack : out.sp = s.sp
  scalar : out.readReg64 .x22 = s.readReg64 .x22
  point : out.readReg64 .x20 = s.readReg64 .x20
  output : out.readReg64 .x19 = s.readReg64 .x19
  index : out.readReg64 .x21 = s.readReg64 .x21
  status : out.status = s.status
  words : ∀ j : Fin 36,
    out.mem.read64 (s.sp + 288#64 + offset j.val) =
      s.mem.read64 (if scalarBit s i then s.readReg64 .x20 + offset j.val
        else s.sp + 288#64 + offset j.val)

theorem choose_replay {base : BitVec 64} {s : State} (i : Fin 256)
    (pc : s.pc = base + 316#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (read : s.mem.canRead (scalarAddr s i) 8 = true)
    (access : ∀ j, j < 36 →
      s.mem.canRead (s.sp + 288#64 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.sp + 288#64 + offset j) 8 = true)
    (apart : SourceApart (s.sp + 288#64) (s.readReg64 .x20)) :
    LinkedExecution base s (chosenEvents s) (chosen s) ∧ Selection s (chosen s) i := by
  let e := examined s
  let m := prepared s
  have probe : Inspected s e i := inspect_effect s i counter read
  have setup : SetupView e m := setup_effect e
  have bit : m.readReg64 .x10 = if scalarBit s i then 1#64 else 0#64 := by
    rw [setup.bit, probe.value]
    rfl
  have stack : m.sp = s.sp := setup.stack.trans probe.stack
  have point : m.readReg64 .x20 = s.readReg64 .x20 := setup.point.trans probe.point
  have mem : m.mem = s.mem := setup.mem.trans probe.memory
  have scratch : m.readReg64 .x14 = s.sp + 288#64 := by rw [setup.scratch, probe.stack]
  have grants : ∀ j, j < 36 →
      m.mem.canRead (m.readReg64 .x14 + offset j) 8 = true ∧
      m.mem.canRead (m.readReg64 .x20 + offset j) 8 = true ∧
      m.mem.canWrite (m.readReg64 .x14 + offset j) 8 = true := by
    intro j hj
    simpa only [mem, scratch, point] using access j hj
  have cursor : m.readReg64 .x13 = offset 0 := by simpa [offset] using setup.cursor
  have path1 := inspect_replay i pc loaded live counter read
  have epc : e.pc = base + 328#64 := by rw [probe.pc, pc, BitVec.add_assoc]; rfl
  have path2 := setup_replay epc (path1.keeps_code loaded) (probe.status.trans live)
  have mpc : m.pc = base + 340#64 := by rw [setup.pc, epc, BitVec.add_assoc]; rfl
  have mlive : m.status = .Running := setup.status.trans (probe.status.trans live)
  have path3 := selectSteps_replay m (scalarBit s i) mpc ((path1.append path2).keeps_code loaded)
    mlive bit cursor grants 36 (by decide)
  have perms := selectSteps_access m (scalarBit s i) bit cursor grants
  have view := selectSteps_view m (scalarBit s i) bit cursor 36 (by decide) perms
  have separation : SourceApart (m.readReg64 .x14) (m.readReg64 .x20) := by simpa only [scratch, point] using apart
  refine ⟨(path1.append path2).append path3, ?_⟩
  change Selection s (selectSteps m 36) i
  constructor
  · rw [view.pc, setup.pc, probe.pc]; simp [BitVec.add_assoc]
  · exact view.stack.trans stack
  · exact view.scalar.trans (setup.scalar.trans probe.scalar)
  · exact view.point.trans point
  · exact view.output.trans (setup.output.trans probe.destination)
  · exact view.index.trans (setup.index.trans probe.counter)
  · exact view.status.trans (setup.status.trans probe.status)
  · intro j
    have word := selectSteps_word m (scalarBit s i) bit cursor grants separation j
    simpa only [scratch, point, mem, sourceWord] using word


#print axioms choose_replay
end Crypto.BlsG2Mul.ARM64
