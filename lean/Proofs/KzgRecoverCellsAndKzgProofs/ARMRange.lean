import Proofs.KzgBatchImages.ARMLengths

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Range
open Crypto.Keccak256 (byteLength)
open Crypto.KzgRecoverCellsAndKzgProofs.Image
open Crypto.Kzg.BatchResult (required)
open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (decodeChunk)

def low : List Instr := [.addSubImm .W64 .SUBS .xzr .x25 64 false, .bCond .CC 1072]
def high : List Instr := [.addSubImm .W64 .SUBS .xzr .x25 128 false, .bCond .HI 1096]
def status (lo : Bool) : Instr := .moveWide .W64 .MOVZ .x0 (if lo then 19 else 20) 0

def count (s : State) := (s.readReg64 .x25).toNat

theorem low_effect (s : State) :
    let t := runDecoded low s
    t.pc = s.pc + (if count s < 64 then 1076#64 else 8#64) ∧
    count t = count s ∧ t.mem = s.mem ∧ t.status = s.status := by
  have cf : (AddWithCarry64 (s.readReg64 (.gpr 25#5)) 18446744073709551551#64 true).2.c =
      decide (64 ≤ count s) := carry64_sub_ge (s.readReg64 .x25) 64#64
  by_cases h : count s < 64
  all_goals
    simp [low,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,ConditionHolds,State.readReg,
      State.writeReg,Reg.x25,cf,h,State.setPState,State.advancePC,State.setPC,BitVec.add_assoc,
      show (64 ≤ count s) = (¬ count s < 64) from propext Nat.not_lt.symm]
  all_goals rfl

theorem high_effect (s : State) :
    let t := runDecoded high s
    t.pc = s.pc + (if 128 < count s then 1100#64 else 8#64) ∧
    t.mem = s.mem ∧ t.status = s.status := by
  have cf : (AddWithCarry64 (s.readReg64 (.gpr 25#5)) 18446744073709551487#64 true).2.c =
      decide (128 ≤ count s) := carry64_sub_ge (s.readReg64 .x25) 128#64
  have zf : (AddWithCarry64 (s.readReg64 (.gpr 25#5)) 18446744073709551487#64 true).2.z =
      decide (count s = 128) := by
    change ((AddWithCarry64 (s.readReg64 .x25) (~~~128#64) true).1 == 0#64) = _
    rw [addWithCarry64_sub]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
    rw [← BitVec.toNat_inj]
    rfl
  simp [high,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,ConditionHolds,State.readReg,
    State.writeReg,Reg.x25,cf,zf,State.setPState,State.advancePC,State.setPC,BitVec.add_assoc]
  split <;> simp_all <;> omega

def emit (s : State) (lo : Bool) := runDecoded [status lo] s

theorem emitted (s : State) (lo : Bool) :
    (emit s lo).readReg64 .x0 = (if lo then 19 else 20) ∧ (emit s lo).mem = s.mem := by
  cases lo <;> exact ⟨rfl,rfl⟩

def layout (code : List (Array UInt8)) : Prop :=
  byteLength (code.take 23) = 92 ∧ byteLength (code.take 25) = 100 ∧
  ((code.drop 23).take 4).mapM decodeChunk = some (low ++ high) ∧
  byteLength (code.take 292) = 1168 ∧ byteLength (code.take 300) = 1200 ∧
  ((code.drop 292).take 1).mapM decodeChunk = some [status true] ∧
  ((code.drop 300).take 1).mapM decodeChunk = some [status false]

theorem linked : layout arm64Instructions := by
  unfold layout
  decide +kernel

/-- The second comparison executes only on the fall-through edge. -/
def run (s : State) :=
  let t := runDecoded low s
  if t.pc = s.pc + 8#64 then runDecoded high t else t

theorem run_effect (s : State) (base : BitVec 64) (start : s.pc = base + 92#64) :
    let t := run s
    t.pc = base + (if count s < 64 then 1168#64 else if 128 < count s then 1200#64 else 108#64) ∧
    t.mem = s.mem ∧ t.status = s.status := by
  let u := runDecoded low s
  obtain ⟨pc,n,mem,ok⟩ := low_effect s
  change u.pc = _ at pc
  change (if u.pc = s.pc + 8#64 then runDecoded high u else u).pc = _ ∧ _
  by_cases small : count s < 64
  · rw [if_pos small] at pc
    have jump : u.pc ≠ s.pc + 8#64 := by rw [pc]; bv_omega
    simp only [run, show runDecoded low s = u by rfl, if_neg jump, if_pos small]
    rw [pc, start, BitVec.add_assoc]
    exact ⟨rfl,mem,ok⟩
  · rw [if_neg small] at pc
    obtain ⟨pc',mem',ok'⟩ := high_effect u
    simp only [run, show runDecoded low s = u by rfl, if_pos pc, if_neg small]
    rw [pc', pc, start, n, BitVec.add_assoc, BitVec.add_assoc]
    refine ⟨?_,mem'.trans mem,ok'.trans ok⟩
    split <;> rfl

theorem rejected (s : State) (base : BitVec 64) (start : s.pc = base + 92#64)
    (v : Input) (space : required 0 ≤ v.capacity)
    (same : v.cells.size = v.indices.length) (indices : count s = v.indices.length)
    (invalid : v.indices.length < 64 ∨ 128 < v.indices.length) :
    let t := run s
    let out := emit t (decide (t.pc = base + 1168#64))
    (t.pc = base + 1168#64 ∨ t.pc = base + 1200#64) ∧
    reference v = (out.readReg64 .x0, none) ∧ out.mem = s.mem := by
  obtain ⟨pc,mem,_⟩ := run_effect s base start
  rw [indices] at pc
  have distinct : base + 1200#64 ≠ base + 1168#64 := by bv_omega
  obtain ⟨rc,untouched⟩ := emitted (run s) (decide ((run s).pc = base + 1168#64))
  dsimp only
  rw [untouched,rc,pc,count_error v space same invalid]
  by_cases short : v.indices.length < 64
  · simp [short,mem]
  · simp [short,invalid.resolve_left short,distinct,mem]

#print axioms run_effect
#print axioms rejected
#print axioms linked
#print axioms low_effect
#print axioms high_effect
#print axioms emitted
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Range
