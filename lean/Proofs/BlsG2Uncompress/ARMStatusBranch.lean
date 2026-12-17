import Proofs.BlsG2Uncompress.ARMContext
import Proofs.BlsFp2Sqrt.ARMBranch

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_pure compare_branch_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)

inductive StatusSite where
  | parseHigh | parseLow | sqrt

def StatusSite.offset : StatusSite → Nat
  | .parseHigh => 0x184
  | .parseLow => 0x194
  | .sqrt => 0x1d4

def StatusSite.displacement : StatusSite → Address
  | .parseHigh => 0x16c
  | .parseLow => 0x15c
  | .sqrt => 0x11c

def StatusSite.branch (site : StatusSite) : Instr :=
  .cbz .W64 true .x0 site.displacement

def StatusSite.target (site : StatusSite) (status : Address) : Nat :=
  if status = 0 then site.offset + 4 else 0x2f0

private theorem status_decode (site : StatusSite) :
    decodeAt (routineImage arm64Instructions) site.offset = some site.branch := by
  cases site <;> decide +kernel

theorem test_status {base : Address} {origin s : State} (site : StatusSite)
    (cur : Cursor base origin s site.offset) (ctx : Context base origin s) :
    let out := execute site.branch s
    LinkedExecution (imageAt base) s [instructionObservation site.branch s] out ∧
      Cursor base origin out (site.target (s.readReg64 .x0)) ∧ out.mem = s.mem := by
  have state : execute site.branch s = if s.readReg64 .x0 = 0 then s.advancePC else s.setPC (s.pc + site.displacement) := by
    change execute (.cbz .W64 true .x0 site.displacement) s = _
    rw [compare_branch_state]
    by_cases accepted : s.readReg64 .x0 = 0 <;> simp [accepted]
  have live : (execute site.branch s).status = .Running := by
    rw [state]
    split <;> exact cur.live
  have run := wrapper_step (op := site.branch) (Operation.pure (compare_branch_pure true .x0 site.displacement))
    cur.pc (by cases site <;> decide) (status_decode site) (ctx.loaded .wrapper) cur.live live
  refine ⟨run, ⟨?_, ?_, ?_, ?_, ?_, live⟩, ?_⟩
  · rw [state]
    unfold StatusSite.target
    split
    · change s.pc + 4#64 = _
      rw [cur.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    · change s.pc + site.displacement = _
      rw [cur.pc, BitVec.add_assoc]
      cases site <;> rfl
  all_goals
    rw [state]
    split
    · first | exact cur.stack | exact cur.inputPointer | exact cur.outputPointer | exact cur.header | rfl
    · first | exact cur.stack | exact cur.inputPointer | exact cur.outputPointer | exact cur.header | rfl

def statusObservation (site : StatusSite) (base sp status : Address) : InstructionObservation :=
  ⟨base + BitVec.ofNat 64 site.offset, base + BitVec.ofNat 64 (site.target status), sp, sp, []⟩

theorem status_observation {base : Address} {origin s : State} (site : StatusSite)
    (cur : Cursor base origin s site.offset) (ctx : Context base origin s) :
    instructionObservation site.branch s = statusObservation site base (workingStack origin) (s.readReg64 .x0) := by
  let out := execute site.branch s
  have next := (test_status site cur ctx).2.1
  change (⟨s.pc, out.pc, s.sp, out.sp, []⟩ : InstructionObservation) = _
  rw [cur.pc, next.pc, cur.stack, next.stack]
  rfl

#print axioms test_status
#print axioms status_observation

end Crypto.BlsG2Uncompress.ARM64
