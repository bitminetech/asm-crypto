import Proofs.BlsG1Neg.ARM64Prefix

namespace Crypto.BlsG1Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (Operands readWords constantAddr)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_outside)

theorem Prepared.readable {base address : Word} {c : Invocation base} {width : Nat}
    (p : Prepared c) (before : c.cpu.mem.canRead address width = true) :
    (prepared c.cpu).mem.canRead address width = true := by
  rw [p.memory, p.secondMemory, copyCoordinateWords, p.firstMemory, copyCoordinateWords, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ before))

theorem Prepared.writable {base address : Word} {c : Invocation base} {width : Nat}
    (p : Prepared c) (before : c.cpu.mem.canWrite address width = true) :
    (prepared c.cpu).mem.canWrite address width = true := by
  rw [p.memory, p.secondMemory, copyCoordinateWords, p.firstMemory, copyCoordinateWords, frameMem]
  simpa using before

theorem Prepared.frame {base address : Word} {c : Invocation base} (p : Prepared c)
    (stack : ¬(frameRegion c.cpu).Contains address)
    (outsideX : ¬(coordinateRegion (outputAddress c.cpu) 0).Contains address)
    (outsideZ : ¬(coordinateRegion (outputAddress c.cpu) 2).Contains address) :
    (prepared c.cpu).mem.cells address = c.cpu.mem.cells address := by
  rw [p.memory, p.secondMemory, copyCoordinateWords,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ (coordinate_valid c.outputValid 2) _ outsideZ),
    p.firstMemory, copyCoordinateWords,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ (coordinate_valid c.outputValid 0) _ outsideX),
    frameMem, writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.frameValid _ stack)]

def called (s : Arm64.State) : Arm64.State := runDecoded [call] (prepared s)

structure CalleeReady {base : Word} (c : Invocation base) : Prop where
  source : (called c.cpu).readReg64 .x1 = coordinate (inputAddress c.cpu) 1
  destination : (called c.cpu).readReg64 .x0 = coordinate (outputAddress c.cpu) 1
  live : (called c.cpu).status = .Running
  pc : (called c.cpu).pc = calleeBase base
  link : (called c.cpu).readReg64 .lr = base + 112#64
  sp : (called c.cpu).sp = (frameRegion c.cpu).base
  memory : (called c.cpu).mem = (prepared c.cpu).mem
  operands : Operands (called c.cpu)
  input : readWords (called c.cpu).mem ((called c.cpu).readReg64 .x1) =
    readWords c.cpu.mem (coordinate (inputAddress c.cpu) 1)
  canonical : (readWords (called c.cpu).mem ((called c.cpu).readReg64 .x1)).value < Crypto.BlsFpNeg.modulus

private theorem read_setPC (s : Arm64.State) (pc : Word) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := by cases s; rfl

theorem branch_register {s : Arm64.State} (pc ret : Word) (r : BitVec 5)
    (different : r ≠ 30#5) :
    ((s.writeReg64 .lr ret).setPC pc).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [read_setPC]
  rw [show Arm64.Reg.lr = .gpr 30#5 from rfl, reg_write_gpr]
  by_cases zero : r = 31#5
  · simp [zero, Arm64.State.readReg64]
  · simp (config := {decide := true}) [different, zero]

private structure BranchResult (base : Word) (s out : Arm64.State) : Prop where
  src : out.readReg64 .x1 = s.readReg64 .x1
  dst : out.readReg64 .x0 = s.readReg64 .x0
  live : out.status = s.status
  pc : out.pc = calleeBase base
  link : out.readReg64 .lr = base + 112#64
  sp : out.sp = s.sp
  mem : out.mem = s.mem

private theorem branch_result (base : Word) (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 arm64CallOffset) :
    BranchResult base s (runDecoded [call] s) := by
  rw [call_effect base s pc]
  refine ⟨branch_register _ _ _ (by decide), branch_register _ _ _ (by decide), rfl, rfl, ?_, rfl, rfl⟩
  rw [read_setPC]
  simp (config := {decide := true}) only [Arm64.Reg.lr, reg_write_gpr, if_false, if_true]

attribute [local irreducible] prepared called

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem prepare_callee {base : Word} (c : Invocation base) (p : Prepared c) : CalleeReady c := by
  have facts : BranchResult base (prepared c.cpu) (called c.cpu) := by
    rw [called]
    exact branch_result base _ p.pc
  have src := facts.src.trans p.src
  have dst := facts.dst.trans p.dst
  have active := facts.live.trans p.live
  have site := facts.pc
  have link := facts.link
  have stack := facts.sp.trans p.sp
  have memory := facts.mem
  have input : readWords (called c.cpu).mem ((called c.cpu).readReg64 .x1) =
      readWords c.cpu.mem (coordinate (inputAddress c.cpu) 1) := by
    rw [src, memory]
    apply words_from_cells (coordinate_valid c.inputValid 1)
    intro address inside
    have atInput := coordinate_inside c.inputValid 1 inside
    apply p.frame
    · exact fun both => c.frameInput address ⟨both, atInput⟩
    · exact fun both => c.disjoint address ⟨atInput, coordinate_inside c.outputValid 0 both⟩
    · exact fun both => c.disjoint address ⟨atInput, coordinate_inside c.outputValid 2 both⟩
  have table : constantAddr (called c.cpu) = (fpModulus base).base := by
    unfold constantAddr fpModulus
    rw [site]
    rfl
  refine ⟨src, dst, active, site, link, stack, memory, ?_, input, by rw [input]; exact c.canonicalY⟩
  constructor
  · intro i
    rw [src, memory, Nat.mul_comm]
    exact p.readable (c.coordinateGrants 1 i.val i.isLt).1
  · intro i
    rw [table, memory]
    exact p.readable (caller_region_read _ _ c.modulusValid c.readModulus _ _
      (by have := i.isLt; change i.val * 8 + 8 ≤ 48; omega))
  · rw [table, memory, ← c.modulus]
    apply words_from_cells c.modulusValid
    intro address inside
    apply p.frame
    · exact fun same => c.frameModulus _ ⟨same, inside⟩
    · exact fun same => c.outputModulus _ ⟨coordinate_inside c.outputValid 0 same, inside⟩
    · exact fun same => c.outputModulus _ ⟨coordinate_inside c.outputValid 2 same, inside⟩
  · intro i
    rw [dst, memory, Nat.mul_comm]
    exact p.writable (c.coordinateGrants 1 i.val i.isLt).2

end Crypto.BlsG1Neg.ARM64
