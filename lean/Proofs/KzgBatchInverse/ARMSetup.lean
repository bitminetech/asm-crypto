import Proofs.KzgBatchInverse.ARMCapture
import Proofs.KzgFrInverse.ARMFixedCopy

namespace Crypto.Kzg.BatchInverse.ARM64
open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region Address)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.Kzg.FrInverse.ARM64 (copyAt copiedAt copied_at_registers copy_literal)
open Crypto.Kzg.BatchInverse.Image (arm64OneDelta)

set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

def oneAddress (base : Address) := base + BitVec.ofInt 64 arm64OneDelta
def selectOne := span 11 3
def clear := span 18 1

theorem setup_bytes :
    loadSize = [.ldr .W64 .X64 false .x21 (.Offset .x1 0)] ∧
    selectOne = [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta-44-40)),
      .addSubImm .W64 .ADD .x11 .x11 40 false, .addSubImm .W64 .ADD .x12 .sp 0 false] ∧
    clear = [.moveWide .W64 .MOVZ .x22 0 0] ∧
    setup = selectOne ++ (copyAt 0 ++ copyAt 16) ++ clear := by decide +kernel

theorem size_effect (s : State) (r : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    runDecoded loadSize s = (s.writeReg64 .x21 (s.mem.read64 (s.readReg64 .x1))).advancePC := by
  rw [setup_bytes.1]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r
  simp (config := {decide := true}) [runDecoded,execInstWithSvc,execLdr,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,Memory.readSized,r]

def selected (s : State) : State :=
  let t := (s.writeReg64 .x11 (s.pc + BitVec.ofInt 64 (arm64OneDelta-44))).writeReg64 .x12 s.sp
  t.setPC (s.pc + 12#64)

theorem select_effect (s : State) : runDecoded selectOne s = selected s := by
  have offset : BitVec.ofInt 64 (arm64OneDelta-44-40) + 40#64 =
      BitVec.ofInt 64 (arm64OneDelta-44) := by decide +kernel
  simp (config := {decide := true}) [setup_bytes.2.1, selected, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.advancePC, State.setPC, State.readReg64,
    State.writeReg64, State.readReg, State.writeReg, RegFile.read, RegFile.write, Reg.x11, Reg.x12,
    BitVec.add_assoc, offset]
  funext i
  by_cases same : i = 11#5 <;> simp [same]

theorem clear_effect (s : State) :
    runDecoded clear s = (s.writeReg64 .x22 0#64).advancePC := by
  simp (config := {decide := true}) [setup_bytes.2.2.1,runDecoded,execInstWithSvc,
    execMoveWide,State.advancePC,State.writeReg,State.writeReg64]


structure Setup (base : Address) (s t : State) : Prop where
  live : t.status = s.status
  stack : t.sp = s.sp
  source : t.readReg64 .x20 = s.readReg64 .x20
  dest : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x21 = s.readReg64 .x21
  index : t.readReg64 .x22 = 0#64
  memory : t.mem = writeLimbs s.mem s.sp (readLimbs s.mem (oneAddress base))
  pc : t.pc = base + 76#64

structure Selected (base : Address) (s t : State) : Prop where
  live : t.status = s.status
  stack : t.sp = s.sp
  source : t.readReg64 .x20 = s.readReg64 .x20
  dest : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x21 = s.readReg64 .x21
  one : t.readReg64 .x11 = oneAddress base
  out : t.readReg64 .x12 = s.sp
  memory : t.mem = s.mem
  pc : t.pc = base + 56#64

theorem selection_regs (base : Address) (s : State) (pc : s.pc = base + 44#64)
    (v : Address) (eq : v = oneAddress base) :
    Selected base s (((s.writeReg64 .x11 v).writeReg64 .x12 s.sp).setPC (s.pc + 12#64)) := by
  constructor <;> simp (config := {decide := true}) [State.readReg64,State.writeReg64,
    State.setPC,RegFile.read,RegFile.write,eq]
  rw [pc,BitVec.add_assoc];rfl

theorem select_offset : 44#64 + BitVec.ofInt 64 (arm64OneDelta-44) =
    BitVec.ofInt 64 arm64OneDelta := by decide +kernel

theorem selection (base : Address) (s : State) (pc : s.pc = base + 44#64) :
    Selected base s (runDecoded selectOne s) := by
  rw [select_effect]
  refine selection_regs base s pc (s.pc + BitVec.ofInt 64 (arm64OneDelta-44)) ?_
  rw [pc,BitVec.add_assoc,select_offset];rfl

structure Copied (s t : State) : Prop where
  live : t.status = s.status
  stack : t.sp = s.sp
  source : t.readReg64 .x20 = s.readReg64 .x20
  dest : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x21 = s.readReg64 .x21
  memory : t.mem = writeLimbs s.mem (s.readReg64 .x12) (readLimbs s.mem (s.readReg64 .x11))
  pc : t.pc = s.pc + 16#64

theorem copied_effect (s : State) (src : Region.Valid ⟨s.readReg64 .x11,32⟩)
    (dst : Region.Valid ⟨s.readReg64 .x12,32⟩)
    (sep : Region.Disjoint ⟨s.readReg64 .x11,32⟩ ⟨s.readReg64 .x12,32⟩)
    (reads : ReadBlock s.mem (s.readReg64 .x11)) (writes : WriteBlock s.mem (s.readReg64 .x12)) :
    Copied s (runDecoded (copyAt 0 ++ copyAt 16) s) := by
  obtain ⟨path,h⟩ := copy_literal s src dst sep reads writes
  rw [path]
  refine ⟨?_,?_,?_,?_,?_,h,?_⟩
  all_goals simp (config := {decide := true}) [copiedAt,State.readReg64,State.writeReg64,
    State.setMem,State.setPC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem clear_done {base : Address} {s t u : State} (p : Selected base s t) (q : Copied t u) :
    Setup base s (runDecoded clear u) := by
  rw [clear_effect]
  constructor <;>
    simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.advancePC,
      RegFile.read,RegFile.write,q.stack,q.live,q.pc,q.memory,p.stack,p.live,p.pc,
      p.memory,p.out,p.one,BitVec.add_assoc]
  · exact q.source.trans p.source
  · exact q.dest.trans p.dest
  · exact q.count.trans p.count
  · have out := p.out
    have one := p.one
    simp (config := {decide := true}) [State.readReg64,RegFile.read] at out one
    rw [out,one]

theorem setup_effect (base : Address) (s : State) (pc : s.pc = base + 44#64)
    (src : Region.Valid ⟨oneAddress base,32⟩) (dst : Region.Valid ⟨s.sp,32⟩)
    (sep : Region.Disjoint ⟨oneAddress base,32⟩ ⟨s.sp,32⟩)
    (reads : ReadBlock s.mem (oneAddress base)) (writes : WriteBlock s.mem s.sp) :
    Setup base s (runDecoded setup s) := by
  rw [setup_bytes.2.2.2,run_append,run_append]
  have p := selection base s pc
  apply clear_done p
  apply copied_effect
  · rw [p.one]; exact src
  · rw [p.out]; exact dst
  · rw [p.one,p.out]; exact sep
  · rw [p.memory,p.one];exact reads
  · rw [p.memory,p.out];exact writes

end Crypto.Kzg.BatchInverse.ARM64
