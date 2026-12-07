import Proofs.P256PointLoad.RISCVFinish
import Proofs.P256PointLoad.RISCVFramePath

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Replay CodeGrants loaded execute checkFragment fragment_replay dataEvents
  dataEvents_append data_grants_of_events)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

theorem scan_checked : checkFragment frameImage 964 (compareOutput ++ [compareResult]) = true := by
  decide +kernel

theorem success_checked : checkFragment frameImage 1010 [successStatus] = true := by
  decide +kernel

def finishReads (p : Addr) : List Access :=
  [96, 104, 112, 120, 0, 8, 16, 24].map (fun off => Access.read (p + off) .double)

theorem finish_observations (s : CPU) :
    dataEvents (compareOutput ++ [compareResult]) s = finishReads (s.reg 2) := by
  simp (config := {decide := true}) [compareOutput, finishReads, dataEvents_append, dataEvents, execute,
    scanWord, xorCoordinate, errorStatus, compareResult, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, BitVec.add_zero]

attribute [local irreducible] compareOutput

def finish (s : CPU) : CPU :=
  let scanned := execute compareOutput s
  let after := compareResult.step scanned
  if scanned.reg 14 = 0#64 then successStatus.step after else after

structure FinishEffect (s out : CPU) : Prop where
  pc : out.pc = s.pc + 48#64
  status : out.reg 10 = if ARM64.differenceMask (slotWords s 96) (slotWords s 0) = 0#64 then 0#64 else 5#64
  stack : out.reg 2 = s.reg 2
  memory : out.mem = s.mem

theorem finish_effect (s : CPU) : FinishEffect s (finish s) := by
  let scanned := execute compareOutput s
  let next := compareResult.step scanned
  have scan := scan_effect s
  have mask : scanned.reg 14 = ARM64.differenceMask (slotWords s 96) (slotWords s 0) := scan.mask
  have after := status_branch scanned
  have marks := success_effect next
  change FinishEffect s (if scanned.reg 14 = 0#64 then successStatus.step next else next)
  by_cases success : scanned.reg 14 = 0#64
  · rw [if_pos success]
    have zero : ARM64.differenceMask (slotWords s 96) (slotWords s 0) = 0#64 := mask.symm.trans success
    constructor
    · rw [marks.1, show next.pc = _ from after.1, if_pos success, show scanned.pc = _ from scan.pc]
      simp only [BitVec.add_assoc]
      rfl
    · rw [marks.2.1, if_pos zero]
    · exact marks.2.2.2.trans (after.2.2.2.trans scan.stack)
    · exact marks.2.2.1.trans (after.2.2.1.trans scan.memory)
  · rw [if_neg success]
    have nonzero : ARM64.differenceMask (slotWords s 96) (slotWords s 0) ≠ 0#64 := fun h => success (mask.trans h)
    constructor
    · rw [show next.pc = _ from after.1, if_neg success, show scanned.pc = _ from scan.pc]
      simp only [BitVec.add_assoc]
      rfl
    · rw [after.2.1, scan.status, if_neg nonzero]
    · exact after.2.2.2.trans scan.stack
    · exact after.2.2.1.trans scan.memory

theorem finish_replay {base : Addr} {s : CPU} (pc : s.pc = base + 964#64)
    (code : loaded frameImage base s) (fetch : CodeGrants frameImage base s)
    (slots : ∀ event ∈ finishReads (s.reg 2), event.permitted s.mem = true) :
    ∃ ops events, Replay frameImage base s ops events (finish s) := by
  let scanned := execute compareOutput s
  let next := compareResult.step scanned
  have path : execute (compareOutput ++ [compareResult]) s = next := by
    simp only [execute_append, next, scanned]
    rfl
  have data := data_grants_of_events (compareOutput ++ [compareResult]) s
    (fun event member => slots event (finish_observations s ▸ member))
  obtain ⟨events, head⟩ := fragment_replay scan_checked pc code fetch data
  rw [path] at head
  change ∃ ops events, Replay frameImage base s ops events (if scanned.reg 14 = 0#64 then successStatus.step next else next)
  by_cases success : scanned.reg 14 = 0#64
  · rw [if_pos success]
    have entry : next.pc = base + 1010#64 := by
      have position : scanned.pc = s.pc + 44#64 := (scan_effect s).pc
      rw [show next.pc = _ from (status_branch scanned).1, if_pos success, position, pc]
      simp only [BitVec.add_assoc]
      rfl
    obtain ⟨present, permission⟩ := head.keeps_code code fetch
    obtain ⟨tail, back⟩ := fragment_replay success_checked entry present permission (by exact ⟨rfl, trivial⟩)
    exact ⟨_, _, head.append back⟩
  · rw [if_neg success]
    exact ⟨_, _, head⟩

end Crypto.P256.PointLoad.RISCV64
