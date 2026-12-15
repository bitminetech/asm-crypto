import Proofs.BlsFinalExponentiation.ARMCompare

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12CyclotomicPow.ARM64 (readable_bytes writable_bytes save_alignment PlatformFrame)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay run_append)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code save_code_events
  writeWords_outside read64_eq_of_cells writeWords_canRead frameEnterEvents decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (replay_linked)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Arm64 (State)

variable {base : Word}

theorem linear_path {ops : List Arm64.Instr} {s : State} {off : Nat}
    (ok : checkStraightLine program off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : (program base).CodeLoaded s.mem) (live : (runDecoded ops s).status = .Running) :
    LinkedExecution base s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨e,p⟩ := fragment_replay ok pc code live
  rw [← p.decoded_events]
  exact replay_linked (imageAt := Image.program base) (routine := Image.wrapper) p (checkStraightLine_permitted ok)

theorem Invocation.saveValid (c : Invocation base) : (saves c.cpu).Valid :=
  stackRegion_valid _ 96 (Nat.le_trans (by decide) c.available)

theorem Invocation.saved (c : Invocation base) (p : Word) (away : ¬(saves c.cpu).Contains p) :
    (enteredState c.cpu 96#64).mem.cells p = c.cpu.mem.cells p :=
  writeWords_outside _ _ _ 12 p (caller_outside_delta _ c.saveValid p away)

theorem Invocation.writes (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  apply writable_bytes
  intro j hj
  apply c.writeExclusive
  left
  apply c.save_inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.saveValid _ (by change _ < 96; omega)

theorem Invocation.headerHit (c : Invocation base) (i : Nat) (ok : i < 8) :
    (buffers c.cpu c.size).work.Contains (c.cpu.readReg64 .x1 + BitVec.ofNat 64 i) :=
  caller_region_contains_offset _ c.valid.scratch i (Nat.lt_of_lt_of_le ok c.valid.header)

theorem Invocation.headerRead (c : Invocation base) :
    (enteredState c.cpu 96#64).mem.canRead ((enteredState c.cpu 96#64).readReg64 .x1) 8 = true := by
  have r : c.cpu.mem.canRead (c.cpu.readReg64 .x1) 8 = true :=
    readable_bytes _ _ _ (fun i ok => c.readExclusive _ (.inr (.inr (c.headerHit i ok))))
  exact writeWords_canRead _ _ _ 12 _ _ r

theorem Invocation.headerValue (c : Invocation base) :
    (enteredState c.cpu 96#64).mem.read64 ((enteredState c.cpu 96#64).readReg64 .x1) =
    BitVec.ofNat 64 c.size := by
  refine Eq.trans ?_ c.extent
  apply read64_eq_of_cells _
  intro i
  exact c.saved _ (fun hit => c.stackWork _ ⟨c.save_inside _ hit,c.headerHit i.val i.isLt⟩)

def guardState (s : State) := afterCheck (enteredState s 96#64)

def guardTrace (base sp ptr : Word) (size : Nat) : List InstructionObservation :=
  frameEnterEvents base sp 96#64 ++ checkEvents (base + 28#64) (sp - 96#64) ptr ++
    [⟨base + 36#64,base + 28#64 + distance size,sp - 96#64,sp - 96#64,[]⟩]

structure Guard (c : Invocation base) (s : State) : Prop where
  path : LinkedExecution base c.cpu (guardTrace base c.cpu.sp (c.cpu.readReg64 .x1) c.size) s
  pc : s.pc = base + 28#64 + distance c.size
  sp : s.sp = c.cpu.sp - 96#64
  live : s.status = .Running
  memory : s.mem = frameMem c.cpu 96#64
  arg0 : s.readReg64 .x0 = c.cpu.readReg64 .x0
  arg1 : s.readReg64 .x1 = c.cpu.readReg64 .x1
  arg2 : s.readReg64 .x2 = c.cpu.readReg64 .x2
  platform : PlatformFrame c.cpu s

theorem guard_run (c : Invocation base) : Guard c (guardState c.cpu) := by
  let parent := enteredState c.cpu 96#64
  have aligned := save_alignment _ (eq_of_beq c.stackAligned)
  have cmp := compare_effect parent c.headerRead
  have branchInfo := branch_effect parent c.size cmp.1 (Buffers.enough c.valid c.headerValue)
  have d := branchInfo.1
  have atEntry : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have parentPc : parent.pc = base + 28#64 := congrArg (· + 28#64) c.pc
  have pp : (probed parent).pc = base + BitVec.ofNat 64 36 := by
    rw [cmp.1.pc,parentPc,BitVec.add_assoc]
    rfl
  have live : (probed parent).status = .Running := cmp.1.live.trans c.live
  have done : (afterCheck parent).status = .Running := d.live.trans c.live
  have code : checkStraightLine program 0 (saveCode 96#64 ++ probe) = true := fragments.1
  have prepared : runDecoded (saveCode 96#64 ++ probe) c.cpu = probed parent := by
    rw [run_append, enter_code _ _ c.stackAligned aligned c.writes]
    rfl
  have front := linear_path code atEntry (c.loaded .wrapper) (by rw [prepared]; exact live)
  rw [prepared,decodedEvents_append,save_code_events _ _ c.stackAligned aligned c.writes,
    enter_code _ _ c.stackAligned aligned c.writes,cmp.2,c.pc] at front
  have jump := wrapper_step (op := branch) pp (by decide) live (front.keeps_code (c.loaded .wrapper))
    fragments.2.1 (.localStep (by decide)) done
  have path := front.append jump
  have pc : (afterCheck parent).pc = base + 28#64 + distance c.size := d.pc.trans (by rw [parentPc])
  refine ⟨?_,pc,d.sp,done,d.mem,d.arg0,d.arg1,d.arg2,?_⟩
  · change LinkedExecution base c.cpu _ (afterCheck parent)
    rw [branchInfo.2,parentPc,BitVec.add_assoc base 28#64 8#64] at path
    exact path
  · let ops := saveCode 96#64 ++ probe ++ [branch]
    have keep := decoded_register_frame (fun n => n == 18) ops c.cpu (by decide +kernel)
    unfold ops at keep
    rw [run_append,prepared] at keep
    exact ⟨keep.regs 18#5 (by decide),keep.vectors,keep.fpsr,keep.threadPointer⟩

end Crypto.BlsFinalExponentiation.ARM64
