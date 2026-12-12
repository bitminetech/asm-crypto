import Proofs.BlsKeyValidatePoint.ARMControl
import Proofs.BlsKeyValidatePoint.Reference
import Proofs.BlsG1InSubgroup.ARMWrapperProbe
import Proofs.BlsG1InSubgroup.ARMComparePublic

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsG1Add.ARM64 (infinityEvents)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1InSubgroup.ARM64 (Probe StartProbe probe_frame)

def scan : List Instr := Probe.product.scan ++ [BlsG1Add.ARM64.compare .x9]

def infinityBranch : Instr := .bCond .EQ 140

theorem finite_bytes :
    checkStraightLine wrapper 52 scan = true ∧ decodeAt wrapper 100 = some infinityBranch := by
  decide +kernel

def finiteNext (ok : Bool) : Address := if ok then 104 else 240

def finiteTrace (base sp : Address) (ok : Bool) : List InstructionObservation :=
  (infinityEvents (base + 52#64) sp (sp + 96#64)).take 12 ++
    [⟨base + 100#64, base + finiteNext ok, sp, sp, []⟩]

theorem finiteTrace_length (base sp : Address) (ok : Bool) :
    (finiteTrace base sp ok).length = 13 := rfl

private theorem scan_trace (s : State) (read : Reads s.mem (s.sp + 96#64)) :
    decodedEvents scan s = (infinityEvents s.pc s.sp (s.sp + 96#64)).take 12 := by
  have h := StartProbe.product.observations s read
  change decodedEvents (scan ++ [.condSelect .W64 .CSINC .x22 .xzr .xzr .EQ]) s =
    infinityEvents s.pc s.sp (s.sp + 96#64) at h
  rw [decodedEvents_append] at h
  have n : (decodedEvents scan s).length = 12 := by
    rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  have taken := congrArg (List.take 12) h
  rwa [List.take_left' n] at taken

private def probeTail : Instr := .condSelect .W64 .CSINC .x22 .xzr .xzr .EQ

private theorem probe_tail_frame (q : State) :
    BlsG1Add.ARM64.ScanEffect q (runDecoded [probeTail] q) 4#64 := by
  constructor <;>
    simp [probeTail, runDecoded, Arm64.execInstWithSvc, Arm64.execCondSelect,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      Arm64.RegFile.write]

private theorem compare_flag (q : State) :
    (runDecoded [BlsG1Add.ARM64.compare .x9] q).pstate.z = (q.readReg64 .x9 == 0#64) := by
  let v := q.readReg64 .x9
  change (Arm64.AddWithCarry64 v 18446744073709551615#64 true).2.z = (v == 0#64)
  have same (x : Address) :
      BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 x)) = x := by
    bv_kernel
  simp [Arm64.AddWithCarry64, same]

attribute [local irreducible] runDecoded

private theorem scan_frame (s : State) (read : Reads s.mem (s.sp + 96#64)) :
    let t := runDecoded scan s
    t.pc = s.pc + 48#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.pstate.z = !finite (BlsG1Double.readPoint s.mem s.sp) := by
  let u := runDecoded scan s
  have frame := probe_frame StartProbe.product s read
  change BlsG1Add.ARM64.ScanEffect s (runDecoded (scan ++ [probeTail]) s) 52#64 at frame
  rw [run_append] at frame
  have tail := probe_tail_frame u
  have pos : u.pc = s.pc + 48#64 := by
    have same := tail.pc.symm.trans frame.pc
    have shifted := congrArg (fun x : Address => x - 4#64) same
    change u.pc + 4#64 - 4#64 = s.pc + 52#64 - 4#64 at shifted
    rw [BitVec.add_sub_cancel] at shifted
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at shifted
    exact shifted
  have keep := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 20) scan s
    (by decide +kernel)
  refine ⟨pos, tail.sp.symm.trans frame.sp, tail.mem.symm.trans frame.mem,
    tail.live.symm.trans frame.live, keep.regs 20 (by decide), ?_⟩
  have reduced := Probe.product.scan_effect s read
  have value : (readWords s.mem (s.sp + 96#64)).value =
      EthLib.Base.ByteOrder.ofLE (BlsG1Double.readPoint s.mem s.sp).z := by
    rw [BlsG1Double.readPoint, BlsFpNeg.ofLE_words]
  rw [scan, run_append, compare_flag, reduced]
  change ((readWords s.mem (s.sp + 96#64)).orReduce == (0 : Address)) = _
  rw [Crypto.BlsG1Add.zero_reduce (readWords s.mem (s.sp + 96#64)), value]
  apply Bool.eq_iff_iff.mpr
  simp [finite, beq_iff_eq]

private theorem infinity_step {base : Address} {u : State} {ok : Bool}
    (atPC : u.pc = base + 100#64) (z : u.pstate.z = !ok) :
    execute infinityBranch u = u.setPC (base + finiteNext ok) := by
  change (if u.pstate.z then u.setPC (u.pc + 140#64) else u.advancePC) = _
  cases ok <;> simp [z, finiteNext, atPC, State.advancePC, State.setPC, BitVec.add_assoc]

structure FiniteResult (base : Address) (s t : State) (ok : Bool) : Prop where
  pc : t.pc = base + finiteNext ok
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = .Running
  output : t.readReg64 .x20 = s.readReg64 .x20

private theorem finish_gate {base : Address} {s u : State} {ok : Bool}
    (scanning : LinkedExecution (imageAt base) s
      ((infinityEvents (base + 52#64) s.sp (s.sp + 96#64)).take 12) u)
    (code : (imageAt base .wrapper).CodeLoaded s.mem)
    (nextPC : u.pc = base + 100#64) (z : u.pstate.z = !ok)
    (active : u.status = .Running) (stack : u.sp = s.sp) (mem : u.mem = s.mem)
    (output : u.readReg64 .x20 = s.readReg64 .x20) :
    ∃ t, LinkedExecution (imageAt base) s (finiteTrace base s.sp ok) t ∧
      FiniteResult base s t ok := by
  have transition := infinity_step nextPC z
  have nextActive : (execute infinityBranch u).status = .Running := by
    rw [transition]
    exact active
  have branching := branch finite_bytes.2 (.localStep (by decide)) nextPC (by decide)
    (scanning.keeps_code code) active nextActive
  have observed : instructionObservation infinityBranch u =
      ⟨base + 100#64, base + finiteNext ok, s.sp, s.sp, []⟩ := by
    change (⟨u.pc, (execute infinityBranch u).pc, u.sp, (execute infinityBranch u).sp, []⟩ :
      InstructionObservation) = _
    rw [transition]
    change (⟨u.pc, base + finiteNext ok, u.sp, u.sp, []⟩ : InstructionObservation) = _
    rw [nextPC, stack]
  rw [observed, transition] at branching
  exact ⟨_, scanning.append branching, ⟨rfl, stack, mem, active, output⟩⟩

attribute [local irreducible] scan

theorem finite_path {base : Address} {s : State} (pc : s.pc = base + 52#64)
    (live : s.status = .Running) (code : (imageAt base .wrapper).CodeLoaded s.mem)
    (read : Reads s.mem (s.sp + 96#64)) :
    let ok := finite (BlsG1Double.readPoint s.mem s.sp)
    ∃ t, LinkedExecution (imageAt base) s (finiteTrace base s.sp ok) t ∧
      FiniteResult base s t ok := by
  obtain ⟨pos, stack, mem, active, output, z⟩ := scan_frame s read
  have scanning := segment finite_bytes.1 pc code (active.trans live)
  rw [scan_trace s read, pc] at scanning
  have nextPC : (runDecoded scan s).pc = base + 100#64 := by
    rw [pos, pc, BitVec.add_assoc]
    rfl
  exact finish_gate scanning code nextPC z (active.trans live) stack mem output

end Crypto.BlsKeyValidatePoint.ARM64
