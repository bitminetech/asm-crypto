import Proofs.BlsFp6MulVStandard.RISCVSchedule
import Proofs.BlsFp6MulV.RISCVRotation

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.BlsFp6MulV.RISCV64 (Phase runCopy copy_prefix_effect setup_effect)
open Crypto.BlsFp6MulVStandard.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.BlsFp2Add.RISCV64 (no_windows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop source target)

set_option maxRecDepth 17000

def allocate : List Op := prepare.take 1
def saveAndPrepare : List Op := prepare.drop 1
def restoreSlots : List Op := ((callerLeave 96).map Op.core).take 13
def finish : List Op := ((callerLeave 96).map Op.core).drop 13

def copyData := copyLoop.take 2
def copyControl := copyLoop.drop 2

theorem copy_parts : copyLoop = copyData ++ copyControl := by decide +kernel

def argsOffset : Phase → Nat
  | .high => 42
  | .middle => 70
  | .low => 96

def loopOffset (kind : Phase) := argsOffset kind + kind.bytes

theorem phase_cert (kind : Phase) :
    checkFragment riscvInstructions (argsOffset kind) kind.setup = true ∧
    checkFragment riscvInstructions (loopOffset kind) copyData = true ∧
    checkFragment riscvInstructions ((loopOffset kind) + 8) copyControl = true ∧
    sizedPhaseChecked 112 [] [] kind.setup = true := by
  cases kind <;> decide +kernel

theorem wrapper_cert :
    (checkFragment riscvInstructions 0 allocate = true ∧ sizedPhaseChecked 112 [] [] allocate = true) ∧
    (checkFragment riscvInstructions 2 saveAndPrepare = true ∧ sizedPhaseChecked 208 [] [2] saveAndPrepare = true) ∧
    (checkFragment riscvInstructions 38 [branch] = true ∧ sizedPhaseChecked 112 [] [] [branch] = true) ∧
    (checkFragment riscvInstructions 120 restoreSlots = true ∧ sizedPhaseChecked 208 [2] [] restoreSlots = true) ∧
    (checkFragment riscvInstructions 146 finish = true ∧ sizedPhaseChecked 112 [] [] finish = true) := by
  decide +kernel

def loopObservations (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => loopObservations s n ++ observations copyLoop (runCopy s n)

set_option maxHeartbeats 4000000 in
private theorem loop_path (kind : Phase) {start s : CPU} (whereAt : s.pc = start.pc + BitVec.ofNat 64 (loopOffset kind))
    (placed : Placed start s) (count : s.reg 7#5 = 12#64)
    (src : (copiedRegion (source s) 12).Valid) (dst : (copiedRegion (target s) 12).Valid)
    (apart : (copiedRegion (target s) 12).Disjoint (copiedRegion (source s) 12))
    (read : ReadWindow (copiedRegion (source s) 12) s.mem)
    (write : WriteWindow (copiedRegion (target s) 12) s.mem)
    (n : Nat) (fits : n ≤ 12) : Path start s (loopObservations s n) (runCopy s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have previous := ih (by omega)
    let curr := runCopy s n
    have run := copy_prefix_effect s count dst src (.inr apart) n (by omega)
    have atLoop : curr.pc = start.pc + BitVec.ofNat 64 (loopOffset kind) := by
      rw [show curr.pc = _ from run.pc, if_neg (by omega : n ≠ 12), whereAt]
    have span : SizedWindows 8 [29] [30] curr := by
      constructor
      · intro r member off aligned room
        have reg : r = 29#5 := by simpa using member
        subst r
        change (Access.read (source curr + BitVec.ofNat 64 off) .double).permitted curr.mem = true
        rw [run.src, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact previous.keeps_grant _ (read _ (by omega) (by change 8*n+off+8 ≤ 96; omega))
      · intro r member off aligned room
        have reg : r = 30#5 := by simpa using member
        subst r
        change (Access.write (target curr + BitVec.ofNat 64 off) .double).permitted curr.mem = true
        rw [run.dst, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact previous.keeps_grant _ (write _ (by omega) (by change 8*n+off+8 ≤ 96; omega))
    have atCopy := previous.keeps_placed placed
    have transfer := Path.one atCopy .wrapper (phase_cert kind).2.1 atLoop
      (sized_phase_grants span (by decide +kernel))
    have atControl : (runDecoded copyData curr).pc = start.pc + BitVec.ofNat 64 ((loopOffset kind) + 8) := by
      rw [linear_run_pc copyData curr (by decide +kernel), atLoop, BitVec.add_assoc, BitVec.ofNat_add]
      rfl
    have control := Path.one (transfer.keeps_placed atCopy) .wrapper (phase_cert kind).2.2.1 atControl
      (no_windows (by decide +kernel))
    change Path start s (loopObservations s n ++ observations copyLoop curr) (runDecoded copyLoop curr)
    rw [copy_parts, observations_append, run_append]
    exact previous.append (transfer.append control)

def phaseEvents (kind : Phase) (s : CPU) :=
  observations kind.setup s ++ loopObservations (runDecoded kind.setup s) 12

theorem phase_path (kind : Phase) {start s : CPU} (whereAt : s.pc = start.pc + BitVec.ofNat 64 (argsOffset kind))
    (placed : Placed start s) (src : (copiedRegion (kind.source s) 12).Valid)
    (dst : (copiedRegion (kind.target s) 12).Valid)
    (apart : (copiedRegion (kind.target s) 12).Disjoint (copiedRegion (kind.source s) 12))
    (read : ReadWindow (copiedRegion (kind.source s) 12) s.mem)
    (write : WriteWindow (copiedRegion (kind.target s) 12) s.mem) :
    Path start s (phaseEvents kind s) (kind.run s) := by
  have setup := setup_effect kind s
  have prep := Path.one placed .wrapper (phase_cert kind).1 whereAt (no_windows (phase_cert kind).2.2.2)
  have pc : (runDecoded kind.setup s).pc = start.pc + BitVec.ofNat 64 (loopOffset kind) := by
    rw [setup.cursor, whereAt, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  have copies := loop_path kind pc (prep.keeps_placed placed) setup.count
    (by rw [setup.source]; exact src) (by rw [setup.target]; exact dst)
    (by rw [setup.target, setup.source]; exact apart)
    (by rw [setup.source, setup.memory]; exact read)
    (by rw [setup.target, setup.memory]; exact write) 12 (by decide)
  exact prep.append copies

end Crypto.BlsFp6MulVStandard.RISCV64
