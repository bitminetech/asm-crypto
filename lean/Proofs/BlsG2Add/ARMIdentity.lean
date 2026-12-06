import Proofs.BlsG2Add.ARMFlagMask
import Proofs.BlsG2Double.ZeroWords

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Instr Reg)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG2Double.ARM64 (testPair)

def zeroCompare : Instr := .addSubImm .W64 .SUBS .xzr .x9 0#12 false

def identityOperand (second : Bool) : Reg := if second then .x20 else .x19

def scanned (s : State) (second : Bool) := runDecoded (zeroWords (identityOperand second)) s

def ZeroReads (s : State) (second : Bool) : Prop :=
  ∀ i : Fin 12, s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

def zeroOr (s : State) (second : Bool) : Word :=
  let z := readFp2 s.mem (s.readReg64 (identityOperand second) + 192#64)
  z.c0.orReduce ||| z.c1.orReduce

structure ScanFacts (s : State) (second : Bool) : Prop where
  reduced : (scanned s second).readReg64 .x9 = zeroOr s second
  memory : (scanned s second).mem = s.mem
  stack : (scanned s second).sp = s.sp
  output : (scanned s second).readReg64 .x19 = s.readReg64 .x19
  input : (scanned s second).readReg64 .x20 = s.readReg64 .x20
  status : (scanned s second).status = s.status
  pc : (scanned s second).pc = s.pc + 80#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem scan_effect (s : State) (second : Bool) (readable : ZeroReads s second) : ScanFacts s second := by
  have a := readable 0
  have b := readable 1
  have c := readable 2
  have d := readable 3
  have e := readable 4
  have f := readable 5
  have g := readable 6
  have h := readable 7
  have i := readable 8
  have j := readable 9
  have k := readable 10
  have l := readable 11
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 0#64) 8 = true at a
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 8#64) 8 = true at b
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 16#64) 8 = true at c
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 24#64) 8 = true at d
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 32#64) 8 = true at e
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 40#64) 8 = true at f
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 48#64) 8 = true at g
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 56#64) 8 = true at h
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 64#64) 8 = true at i
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 72#64) 8 = true at j
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 80#64) 8 = true at k
  change s.mem.canRead (s.readReg64 (identityOperand second) + 192#64 + 88#64) 8 = true at l
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at a b c d e f g h i j k l
  cases second <;>
    simp only [identityOperand,if_true,Bool.false_eq_true,if_false,State.readReg64,Arm64.RegFile.read,
      Arm64.Reg.x19,Arm64.Reg.x20,BitVec.reduceBEq,Bool.false_eq_true] at a b c d e f g h i j k l <;>
    constructor <;>
    simp (config := {decide := true}) [scanned, zeroWords, identityOperand, testPair, addImm, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19, Arm64.Reg.x20,
      zeroOr, readFp2, readWords, Words.orReduce, addWithCarry64_add, BitVec.add_assoc, BitVec.or_assoc,
      a, b, c, d, e, f, g, h, i, j, k, l]


private theorem zero_cmp (w : BitVec 64) :
    (Arm64.evalAddSub .W64 .SUBS w 0).2.map Arm64.PState.z = some (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    bv_kernel
  simp [Arm64.evalAddSub, Arm64.AddWithCarry64, same]

private theorem identity_phases (s : State) (second : Bool) (dest : Reg) :
    runDecoded (identity (identityOperand second) dest) s =
      execute (flagMask dest) (execute zeroCompare (scanned s second)) := by
  unfold identity
  rw [run_append]
  rfl

attribute [local irreducible] scanned runDecoded

theorem identity_mask (s : State) (second : Bool) (dest : Reg)
    (permitted : dest ∈ ([.x22,.x23,.x24,.x25] : List Reg))
    (readable : ZeroReads s second) :
    let t := runDecoded (identity (identityOperand second) dest) s
    t.readReg64 dest = mask (pairZero (readFp2 s.mem (s.readReg64 (identityOperand second)+192#64)).values) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc+88#64 := by
  let mid := scanned s second
  have facts := scan_effect s second readable
  let flags := execute zeroCompare mid
  have z : flags.pstate.z = (mid.readReg64 .x9 == 0#64) := by
    have h := zero_cmp (mid.readReg64 .x9)
    change some (Arm64.AddWithCarry64 (mid.readReg64 .x9) 18446744073709551615#64 true).2.z = _ at h
    exact Option.some.inj h
  let a := readFp2 s.mem (s.readReg64 (identityOperand second)+192#64)
  have check : flags.pstate.z = pairZero a.values := by
    rw [z,facts.reduced]
    exact BlsG2Double.zero_components a.c0 a.c1
  dsimp only
  rw [identity_phases]
  refine ⟨(flag_mask_reg dest flags permitted).trans (congrArg mask check),?_,?_,?_,?_⟩
  all_goals rw [flag_mask_step]
  · exact facts.memory
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at permitted
    rcases permitted with rfl | rfl | rfl | rfl <;> exact facts.stack
  · exact facts.status
  · change mid.pc+4#64+4#64 = _
    rw [facts.pc]
    simp only [BitVec.add_assoc]
    rfl

end Crypto.BlsG2Add.ARM64
