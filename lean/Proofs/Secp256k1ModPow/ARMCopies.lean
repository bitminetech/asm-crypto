import Proofs.Secp256k1ModPow.ARMInitial

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)

def copyBase : List Arm64.Instr := copyWords .sp .x0 0 0

def copyInitial : List Arm64.Instr := copyWords .sp .x21 32 40

def initializeState (s : Arm64.State) : Arm64.State := runDecoded ((copyBase ++ copyInitial) ++ counterInit) s

def entireTable (s : Arm64.State) : Region := ⟨s.readReg64 .x21, 104⟩

abbrev baseInput (s : Arm64.State) := readLimbs s.mem (s.readReg64 .x0)

abbrev oneInput (s : Arm64.State) := readLimbs s.mem (s.readReg64 .x21 + 40#64)

abbrev baseMemory (s : Arm64.State) := writeLimbs s.mem s.sp (baseInput s)

abbrev initialMemory (s : Arm64.State) := writeLimbs (baseMemory s) (s.sp + 32#64) (oneInput s)

structure CopyResources (s : Arm64.State) : Prop where
  base : ReadBlock s.mem (s.readReg64 .x0)
  one : ReadBlock s.mem (s.readReg64 .x21 + 40#64)
  baseWrites : WriteBlock s.mem s.sp
  initialWrites : WriteBlock s.mem (s.sp + 32#64)
  baseValid : (baseRegion s.sp).Valid
  entireValid : (entireTable s).Valid
  baseTable : (baseRegion s.sp).Disjoint (entireTable s)

structure Initialized (s t : Arm64.State) : Prop where
  memory : t.mem = initialMemory s
  stack : t.sp = s.sp
  status : t.status = s.status
  pc : t.pc = s.pc + 52#64
  result : t.readReg64 .x19 = s.readReg64 .x19
  exponent : t.readReg64 .x20 = s.readReg64 .x20
  table : t.readReg64 .x21 = s.readReg64 .x21
  index : t.readReg64 .x22 = 255#64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem initialize_effect (s : Arm64.State) (r : CopyResources s) : Initialized s (initializeState s) := by
  let base := runDecoded copyBase s
  have b := copy_effect s .sp .x0 0 0 (by decide) (by simpa using r.base) (by simpa using r.baseWrites)
  have baseMemoryEq : base.mem = baseMemory s := by simpa [copyBase, baseMemory, baseInput] using b.memory
  have baseStack : base.sp = s.sp := b.stack
  have baseStatus : base.status = s.status := b.status
  have basePC : base.pc = s.pc + 24#64 := b.pc
  have baseResult : base.readReg64 .x19 = s.readReg64 .x19 := b.saved ⟨1, by decide⟩
  have baseExp : base.readReg64 .x20 = s.readReg64 .x20 := b.saved ⟨2, by decide⟩
  have baseTable : base.readReg64 .x21 = s.readReg64 .x21 := b.saved ⟨3, by decide⟩
  have oneReads : ReadBlock base.mem (base.readReg64 .x21 + 40#64) := by
    rw [baseMemoryEq, baseTable]
    exact assigned_reads _ _ _ _ r.one
  have initialWrites : WriteBlock base.mem (base.sp + 32#64) := by
    rw [baseMemoryEq, baseStack]
    exact assigned_writes _ _ _ _ r.initialWrites
  let c := runDecoded copyInitial base
  have init := copy_effect base .sp .x21 32 40 (by decide) (by simpa using oneReads) (by simpa using initialWrites)
  have oneContent : readLimbs base.mem (base.readReg64 .x21 + 40#64) = oneInput s := by
    rw [baseMemoryEq, baseTable]
    exact limbs_preserved s.mem (baseRegion s.sp) (entireTable s) (baseInput s) 40
      (by change 32 ≤ 32; exact Nat.le_refl _) (by change 72 ≤ 104; decide)
      r.baseValid r.entireValid r.baseTable
  have finishMemory : c.mem = initialMemory s := by
    change (runDecoded copyInitial base).mem = _
    unfold copyInitial
    rw [init.memory]
    change writeLimbs base.mem (base.sp + 32#64) (readLimbs base.mem (base.readReg64 .x21 + 40#64)) = _
    rw [oneContent, baseMemoryEq, baseStack]
  have cStack : c.sp = s.sp := init.stack.trans baseStack
  have cStatus : c.status = s.status := init.status.trans baseStatus
  have cPC : c.pc = s.pc + 24#64 + 24#64 := init.pc.trans (congrArg (· + 24#64) basePC)
  have cResult : c.readReg64 .x19 = s.readReg64 .x19 := (init.saved ⟨1, by decide⟩).trans baseResult
  have cExp : c.readReg64 .x20 = s.readReg64 .x20 := (init.saved ⟨2, by decide⟩).trans baseExp
  have cTable : c.readReg64 .x21 = s.readReg64 .x21 := (init.saved ⟨3, by decide⟩).trans baseTable
  unfold initializeState
  rw [run_append, run_append]
  change Initialized s (runDecoded counterInit c)
  rw [counter_effect]
  constructor
  · exact finishMemory
  · exact cStack
  · exact cStatus
  · change c.pc + 4#64 = _
    rw [cPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · simpa (config := {decide := true}) [Arm64.Reg.x22, Arm64.Reg.x19] using cResult
  · simpa (config := {decide := true}) [Arm64.Reg.x22, Arm64.Reg.x20] using cExp
  · simpa (config := {decide := true}) [Arm64.Reg.x22, Arm64.Reg.x21] using cTable
  · simp (config := {decide := true}) [Arm64.Reg.x22]

end Crypto.Secp256k1.ModPow.ARM64
