import Proofs.BlsG2Neg.ARM64Prefix
import Proofs.BlsG1Neg.ARM64Layout

namespace Crypto.BlsG2Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2NegStandard.ARM64 (Operands SecondCoefficient readCoefficients constantAddr offset)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Add.ARM64 (high_outside)
open Crypto.BlsG1Neg.ARM64 (words_from_cells)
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
  source : (called c.cpu).readReg64 .x0 = coordinate (inputAddress c.cpu) 1
  destination : (called c.cpu).readReg64 .x1 = coordinate (outputAddress c.cpu) 1
  live : (called c.cpu).status = .Running
  pc : (called c.cpu).pc = calleeBase base
  link : (called c.cpu).readReg64 .lr = base + 160#64
  sp : (called c.cpu).sp = (frameRegion c.cpu).base
  memory : (called c.cpu).mem = (prepared c.cpu).mem
  low : Operands false (called c.cpu)
  high : SecondCoefficient (called c.cpu)
  input : readCoefficients (called c.cpu).mem ((called c.cpu).readReg64 .x0) =
    readCoefficients c.cpu.mem (coordinate (inputAddress c.cpu) 1)
  canonical : (readCoefficients (called c.cpu).mem ((called c.cpu).readReg64 .x0)).canonical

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
  src : out.readReg64 .x0 = s.readReg64 .x0
  dst : out.readReg64 .x1 = s.readReg64 .x1
  live : out.status = s.status
  pc : out.pc = calleeBase base
  link : out.readReg64 .lr = base + 160#64
  sp : out.sp = s.sp
  mem : out.mem = s.mem

private theorem branch_result (base : Word) (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 arm64CallOffset) :
    BranchResult base s (runDecoded [call] s) := by
  rw [call_effect base s pc]
  refine ⟨branch_register _ _ _ (by decide), branch_register _ _ _ (by decide), rfl, rfl, ?_, rfl, rfl⟩
  rw [read_setPC]
  simp (config := {decide := true}) only [Arm64.Reg.lr, reg_write_gpr, if_false, if_true, arm64CallOffset]

attribute [local irreducible] prepared called

private theorem preparedInput {base : Word} {c : Invocation base} (p : Prepared c) :
    readCoefficients (prepared c.cpu).mem (coordinate (inputAddress c.cpu) 1) =
      readCoefficients c.cpu.mem (coordinate (inputAddress c.cpu) 1) := by
  let srcY := coordinate (inputAddress c.cpu) 1
  have ySource := coordinate_valid c.inputValid 1
  have yDestination := coordinate_valid c.outputValid 1
  have sourceIn : ∀ address, (coordinateRegion (inputAddress c.cpu) 1).Contains address →
      (prepared c.cpu).mem.cells address = c.cpu.mem.cells address := by
    intro address inside
    have atInput := coordinate_inside c.inputValid 1 inside
    apply p.frame
    · exact fun both => c.frameInput address ⟨both, atInput⟩
    · exact fun both => coordinate_disjoint c.inputValid c.outputValid c.sameOrDisjoint
        (i := 1) (j := 0) (by decide) address ⟨inside, both⟩
    · exact fun both => coordinate_disjoint c.inputValid c.outputValid c.sameOrDisjoint
        (i := 1) (j := 2) (by decide) address ⟨inside, both⟩
  unfold readCoefficients
  apply congrArg₂ Coefficients.mk
  · apply words_from_cells (a := srcY)
    · change srcY.toNat + 48 ≤ 2 ^ 64
      change srcY.toNat + 96 ≤ 2 ^ 64 at ySource
      omega
    · intro address inside
      apply sourceIn
      change srcY.toNat ≤ address.toNat ∧ address.toNat < srcY.toNat + 96
      change srcY.toNat ≤ address.toNat ∧ address.toNat < srcY.toNat + 48 at inside
      omega
  · have hi : (srcY + 48#64).toNat = srcY.toNat + 48 := by
      change srcY.toNat + 96 ≤ 2 ^ 64 at ySource
      rw [BitVec.toNat_add, show (48#64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega : srcY.toNat + 48 < 2 ^ 64)]
    apply words_from_cells
    · change (srcY + 48#64).toNat + 48 ≤ 2 ^ 64
      rw [hi]
      exact ySource
    · intro address inside
      apply sourceIn
      change srcY.toNat ≤ address.toNat ∧ address.toNat < srcY.toNat + 96
      change (srcY + 48#64).toNat ≤ address.toNat ∧ address.toNat < (srcY + 48#64).toNat + 48 at inside
      rw [hi] at inside
      omega

private theorem preparedModulus {base : Word} {c : Invocation base} (p : Prepared c) :
    readWords (prepared c.cpu).mem (fpModulus base).base = modulusWords := by
  rw [← c.modulus]
  apply words_from_cells c.modulusValid
  intro address inside
  apply p.frame
  · exact fun same => c.frameModulus _ ⟨same, inside⟩
  · exact fun same => c.outputModulus _ ⟨coordinate_inside c.outputValid 0 same, inside⟩
  · exact fun same => c.outputModulus _ ⟨coordinate_inside c.outputValid 2 same, inside⟩

set_option maxRecDepth 8192 in
private theorem readyOperands {base : Word} {c : Invocation base} (p : Prepared c) (machine : Arm64.State)
    (src : machine.readReg64 .x0 = coordinate (inputAddress c.cpu) 1)
    (dst : machine.readReg64 .x1 = coordinate (outputAddress c.cpu) 1)
    (site : machine.pc = calleeBase base)
    (memory : machine.mem = (prepared c.cpu).mem) (high : Bool) :
    Operands high (if high then {machine with pc := machine.pc + 116#64} else machine) := by
  let srcY := coordinate (inputAddress c.cpu) 1
  let dstY := coordinate (outputAddress c.cpu) 1
  have modulusRead (i : Fin 6) :
      (prepared c.cpu).mem.canRead ((fpModulus base).base + BitVec.ofNat 64 (i.val * 8)) 8 = true :=
    p.readable (caller_region_read _ _ c.modulusValid c.readModulus _ _
      (by have := i.isLt; change i.val * 8 + 8 ≤ 48; omega))
  let highState := {machine with pc := machine.pc + 116#64}
  have coefficientWidth (high : Bool) (i : Fin 6) :
      offset high + BitVec.ofNat 64 (i.val * 8) =
        BitVec.ofNat 64 (8 * (if high then i.val + 6 else i.val)) := by
    have narrow := i.isLt
    cases high <;> simp [offset, ← BitVec.ofNat_add] <;> congr 1 <;> omega
  let state := if high then highState else machine
  have table : constantAddr high state = (fpModulus base).base := by
    cases high <;> simp [state, highState, constantAddr, fpModulus,
      Crypto.BlsFp2NegStandard.ARM64.modulusRegion, site, BitVec.add_assoc] <;> rfl
  have stateMemory : state.mem = (prepared c.cpu).mem := by cases high <;> exact memory
  have stateRead : state.readReg64 .x0 = srcY := by cases high <;> exact src
  have stateWrite : state.readReg64 .x1 = dstY := by cases high <;> exact dst
  change Operands high state
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    change state.mem.canRead
      (state.readReg64 .x0 + offset high + BitVec.ofNat 64 (i.val * 8)) 8 = true
    rw [stateRead, stateMemory, BitVec.add_assoc, coefficientWidth]
    exact p.readable (c.coordinateGrants 1
      (if high then i.val + 6 else i.val) (by have := i.isLt; cases high <;> simp <;> omega)).1
  · intro i
    rw [table, stateMemory]
    exact modulusRead i
  · rw [table, stateMemory]
    exact preparedModulus p
  · intro i
    change state.mem.canWrite
      (state.readReg64 .x1 + offset high + BitVec.ofNat 64 (i.val * 8)) 8 = true
    rw [stateWrite, stateMemory, BitVec.add_assoc, coefficientWidth]
    exact p.writable (c.coordinateGrants 1
      (if high then i.val + 6 else i.val) (by have := i.isLt; cases high <;> simp <;> omega)).2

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
  let srcY := coordinate (inputAddress c.cpu) 1
  let dstY := coordinate (outputAddress c.cpu) 1
  have ySource := coordinate_valid c.inputValid 1
  have yDestination := coordinate_valid c.outputValid 1
  have input : readCoefficients (called c.cpu).mem ((called c.cpu).readReg64 .x0) =
      readCoefficients c.cpu.mem srcY := by
    rw [src, memory]
    exact preparedInput p
  have low := readyOperands p (called c.cpu) src dst site memory false
  have high := readyOperands p (called c.cpu) src dst site memory true
  refine ⟨src, dst, active, site, link, stack, memory, low, ⟨high, ?_, ?_⟩,
    input, by rw [input]; exact c.canonicalY⟩
  · rw [src, dst]
    exact high_outside _ _ yDestination ySource (coordinate_alias c.inputValid c.outputValid
      c.sameOrDisjoint 1 |>.imp Eq.symm (fun apart p both => apart p ⟨both.2, both.1⟩))
  · intro i
    have table : constantAddr false (called c.cpu) = (fpModulus base).base := by
      unfold constantAddr fpModulus Crypto.BlsFp2NegStandard.ARM64.modulusRegion
      rw [site]
      rfl
    rw [table, dst]
    apply caller_outside_delta (⟨dstY, 48⟩ : Region)
    · change dstY.toNat + 48 ≤ 2 ^ 64
      change dstY.toNat + 96 ≤ 2 ^ 64 at yDestination
      omega
    · intro overlap
      apply c.outputModulus _
      refine ⟨coordinate_inside c.outputValid 1 ?_, caller_region_contains_offset _ c.modulusValid _ i.isLt⟩
      change dstY.toNat ≤ _ ∧ _ < dstY.toNat + 96
      change dstY.toNat ≤ _ ∧ _ < dstY.toNat + 48 at overlap
      omega

end Crypto.BlsG2Neg.ARM64
