import Proofs.BlsFp6NegStandard.RISCVReplay
import Proofs.BlsFp6NegStandard.RISCVSerial
import Proofs.BlsFp2NegStandard.RISCVRun
import Proofs.BlsFp2Add.RISCVRun

namespace Crypto.BlsFp6NegStandard.RISCV64

open Crypto.BlsFp6Neg

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.BlsFp2Add.RISCV64 (no_windows)

local notation "F2" => Crypto.BlsFp2NegStandard.RISCV64.execute
local notation "F2obs" => Crypto.BlsFp2NegStandard.RISCV64.observation

abbrev allocate := Crypto.BlsFp2NegStandard.RISCV64.allocate
abbrev saves := Crypto.BlsFp2NegStandard.RISCV64.enterAfterAllocate
abbrev reload := Crypto.BlsFp2NegStandard.RISCV64.loadSaved
abbrev finish := Crypto.BlsFp2NegStandard.RISCV64.returnAfterSaved

def argumentCode (i : Fin 3) : List Op := (args i).map .core

set_option maxRecDepth 10000 in
theorem wrapper_layout :
    checkFragment riscvInstructions 0 allocate = true ∧
    checkFragment riscvInstructions 2 saves = true ∧
    (∀ i : Fin 3, checkFragment riscvInstructions (callOffset i) [callInstruction i] = true) ∧
    checkFragment riscvInstructions 40 (argumentCode 1) = true ∧
    checkFragment riscvInstructions 52 (argumentCode 2) = true ∧
    checkFragment riscvInstructions 64 reload = true ∧
    checkFragment riscvInstructions 90 finish = true := by
  decide +kernel

theorem wrapper_accesses :
    sizedPhaseChecked 112 [] [] allocate = true ∧
    sizedPhaseChecked 112 [] [2] saves = true ∧
    (∀ i : Fin 3, sizedPhaseChecked 112 [] [] [callInstruction i] = true) ∧
    sizedPhaseChecked 112 [] [] (argumentCode 1) = true ∧
    sizedPhaseChecked 112 [] [] (argumentCode 2) = true ∧
    sizedPhaseChecked 112 [2] [] reload = true ∧
    sizedPhaseChecked 112 [] [] finish = true := by
  decide +kernel

def observation (s : CPU) : List (List Access) :=
  observations enter s ++
  observations [callInstruction 0] (firstReady s) ++ F2obs (firstEntry s) ++
  observations (argumentCode 1) (firstReturned s) ++
  observations [callInstruction 1] (secondReady s) ++ F2obs (secondEntry s) ++
  observations (argumentCode 2) (secondReturned s) ++
  observations [callInstruction 2] (thirdReady s) ++ F2obs (thirdEntry s) ++
  observations ((callerLeave 0).map .core) (thirdReturned s)

private theorem sub_grant_read {u : CPU} {base : Crypto.RISCV64.Addr}
    (i : Fin 3) (grant : ReadWindow (fullRegion base) u.mem) :
    ReadWindow (coefficientRegion base i) u.mem := by
  intro off align bounds
  change (Access.read ((base + BitVec.ofNat 64 (96 * i.val)) + BitVec.ofNat 64 off) .double).permitted u.mem = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply grant
  · omega
  · change 96 * i.val + off + 8 ≤ 288
    have := i.isLt
    change off + 8 ≤ 96 at bounds
    omega

private theorem sub_grant_write {u : CPU} {base : Crypto.RISCV64.Addr}
    (i : Fin 3) (grant : WriteWindow (fullRegion base) u.mem) :
    WriteWindow (coefficientRegion base i) u.mem := by
  intro off align bounds
  change (Access.write ((base + BitVec.ofNat 64 (96 * i.val)) + BitVec.ofNat 64 off) .double).permitted u.mem = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply grant
  · omega
  · change 96 * i.val + off + 8 ≤ 288
    have := i.isLt
    change off + 8 ≤ 96 at bounds
    omega

private theorem child_permissions {s curr : CPU} {lane : Fin 3}
    (ready : Ready s curr lane) (allowed : Permissions s (dispatch lane curr)) :
    Crypto.BlsFp2NegStandard.RISCV64.Permissions (dispatch lane curr) (dispatch lane curr) := by
  obtain ⟨dst, left, frame, pool⟩ := child_addresses s curr lane ready
  constructor
  · rw [left]
    exact sub_grant_read lane allowed.left
  · rw [pool]
    exact allowed.table
  · rw [dst]
    exact sub_grant_write lane allowed.result
  · rw [frame]
    intro off aligned fits
    exact allowed.stackRead off aligned (by change off + 8 ≤ 112 at fits; change off + 8 ≤ 224; omega)
  · rw [frame]
    intro off aligned fits
    exact allowed.stackWrite off aligned (by change off + 8 ≤ 112 at fits; change off + 8 ≤ 224; omega)

private theorem call_path {s curr : CPU} {lane : Fin 3} (ready : Ready s curr lane) (placed : Placed s curr) :
    Path s curr (observations [callInstruction lane] curr) (dispatch lane curr) :=
  Path.one placed .caller (wrapper_layout.2.2.1 lane) ready.pc
    (no_windows (wrapper_accesses.2.2.1 lane))

private theorem nested_path {s curr : CPU} {lane : Fin 3} (ready : Ready s curr lane)
    (b : Boundary s) (before : MemoryProgress s curr lane.val)
    (placed : Placed s (dispatch lane curr)) (allowed : Permissions s (dispatch lane curr)) :
    Path s (dispatch lane curr) (F2obs (dispatch lane curr)) (F2 (dispatch lane curr)) := by
  have entry := entry_facts s curr b lane ready before
  have target := dispatch_target s lane curr ready.pc
  exact Path.child target (Crypto.BlsFp2NegStandard.RISCV64.run entry.boundary
    (placed.for_child target) (child_permissions ready allowed))

private theorem stack_writes {s curr : CPU} (permitted : Permissions s curr)
    (pointer : curr.reg 2#5 = (savedArea s).base) : SizedWindows 112 [] [2] curr := by
  refine ⟨by simp, ?_⟩
  intro r member off aligned room
  have rSP : r = 2#5 := by simpa using member
  subst r
  rw [pointer, saved_position, BitVec.add_assoc, ← show BitVec.ofNat 64 112 = 112#64 from rfl, ← BitVec.ofNat_add]
  exact permitted.stackWrite _ (by omega) (by change 112 + off + 8 ≤ 224; omega)

private theorem stack_reads {s curr : CPU} (permitted : Permissions s curr)
    (pointer : curr.reg 2#5 = (savedArea s).base) : SizedWindows 112 [2] [] curr := by
  refine ⟨?_, by simp⟩
  intro r member off aligned room
  have rSP : r = 2#5 := by simpa using member
  subst r
  rw [pointer, saved_position, BitVec.add_assoc, ← show BitVec.ofNat 64 112 = 112#64 from rfl, ← BitVec.ofNat_add]
  exact permitted.stackRead _ (by omega) (by change 112 + off + 8 ≤ 224; omega)

private theorem start_path (s : CPU) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observations enter s) (firstReady s) := by
  let allocated := runDecoded allocate s
  have allocatePC : s.pc = Image.addr s .caller + BitVec.ofNat 64 0 := by simp [Image.addr]
  have reserve := Path.one placed .caller wrapper_layout.1 allocatePC (no_windows wrapper_accesses.1)
  obtain ⟨savePC, saveSP⟩ := Crypto.BlsFp2NegStandard.RISCV64.after_allocate s
  have saveAt : allocated.pc = Image.addr s .caller + BitVec.ofNat 64 2 := savePC
  have savePath := Path.one (reserve.keeps_placed placed) .caller wrapper_layout.2.1 saveAt
    (sized_phase_grants (stack_writes (reserve.keeps_permissions allowed) saveSP) wrapper_accesses.2.1)
  unfold firstReady
  rw [show enter = allocate ++ saves from Crypto.BlsFp2NegStandard.RISCV64.enter_parts, observations_append, run_append]
  exact reserve.append savePath

private theorem args_path {s curr : CPU} {lane : Fin 3} {offset : Nat} (placed : Placed s curr)
    (check : checkFragment riscvInstructions offset (argumentCode lane) = true)
    (window : sizedPhaseChecked 112 [] [] (argumentCode lane) = true)
    (pc : curr.pc = s.pc + BitVec.ofNat 64 offset) :
    Path s curr (observations (argumentCode lane) curr) (prepare lane curr) :=
  Path.one placed .caller check pc (no_windows window)

private theorem end_path {s curr : CPU} (placed : Placed s curr) (allowed : Permissions s curr)
    (pc : curr.pc = s.pc + 64#64) (st : curr.reg 2#5 = (savedArea s).base) :
    Path s curr (observations ((callerLeave 0).map .core) curr) (runDecoded ((callerLeave 0).map .core) curr) := by
  have body := Path.one placed .caller wrapper_layout.2.2.2.2.2.1 pc
    (sized_phase_grants (stack_reads allowed st) wrapper_accesses.2.2.2.2.2.1)
  have retAt : (runDecoded reload curr).pc = s.pc + 90#64 := by
    have shape := Crypto.AES128CTR.RISCV64.linear_run_pc reload curr (by decide +kernel)
    rw [shape, pc, BitVec.add_assoc]
    rfl
  have tail := Path.one (body.keeps_placed placed) .caller wrapper_layout.2.2.2.2.2.2 retAt
    (no_windows wrapper_accesses.2.2.2.2.2.2)
  rw [Crypto.BlsFp2NegStandard.RISCV64.leave_parts, observations_append, run_append]
  exact body.append tail

set_option maxRecDepth 15000 in
set_option maxHeartbeats 8000000 in
theorem run (s : CPU) (b : Boundary s) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observation s) (fullRun s) := by
  have initial : MemoryProgress s (firstReady s) 0 :=
    ⟨fun p _ _ => congrArg (fun m : Crypto.RISCV64.Memory => m.cells p)
      (Crypto.BlsFp2NegStandard.RISCV64.lower_setup s).mem, fun i impossible => by omega⟩
  have launch := start_path s placed allowed
  have lowReady := first_ready s
  have outer1 := call_path lowReady (launch.keeps_placed placed)
  have throughCall := launch.append outer1
  have first := nested_path lowReady b initial (throughCall.keeps_placed placed) (throughCall.keeps_permissions allowed)
  have throughFirst := throughCall.append first
  obtain ⟨ret1, mem1⟩ := advance s (firstReady s) b 0 lowReady initial
  have middle := next_ready s (firstReturned s) 0 1 ret1 (by decide) (by decide)
  have args2 := args_path (throughFirst.keeps_placed placed) wrapper_layout.2.2.2.1 wrapper_accesses.2.2.2.1 ret1.pc
  have throughArgs2 := throughFirst.append args2
  have outer2 := call_path middle (throughArgs2.keeps_placed placed)
  have throughCall2 := throughArgs2.append outer2
  have input2 := memory_progress_congr (prepare_nonzero 1 (by decide) (firstReturned s)).1.symm mem1
  have second := nested_path middle b input2 (throughCall2.keeps_placed placed) (throughCall2.keeps_permissions allowed)
  have throughSecond := throughCall2.append second
  obtain ⟨ret2, mem2⟩ := advance s (secondReady s) b 1 middle input2
  have high := next_ready s (secondReturned s) 1 2 ret2 (by decide) (by decide)
  have args3 := args_path (throughSecond.keeps_placed placed) wrapper_layout.2.2.2.2.1 wrapper_accesses.2.2.2.2.1 ret2.pc
  have throughArgs3 := throughSecond.append args3
  have outer3 := call_path high (throughArgs3.keeps_placed placed)
  have throughCall3 := throughArgs3.append outer3
  have input3 := memory_progress_congr (prepare_nonzero 2 (by decide) (secondReturned s)).1.symm mem2
  have third := nested_path high b input3 (throughCall3.keeps_placed placed) (throughCall3.keeps_permissions allowed)
  have throughThird := throughCall3.append third
  obtain ⟨ret3, _⟩ := advance s (thirdReady s) b 2 high input3
  have ending := end_path (throughThird.keeps_placed placed) (throughThird.keeps_permissions allowed) ret3.pc ret3.stack
  simpa only [observation, List.append_assoc] using throughThird.append ending

end Crypto.BlsFp6NegStandard.RISCV64
