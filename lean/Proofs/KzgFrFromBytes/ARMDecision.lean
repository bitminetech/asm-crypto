import Proofs.KzgFrFromBytes.ARMStart

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead)
open Crypto.Poly1305.ARM64 (run_append)

def modulusAt (base : pword) : pword := base + BitVec.ofNat 64 (arm64R2Offset - 72)

def located (s : State) : State :=
  let address := modulusAt s.pc
  let start := (prefixState s).writeReg64 .x15 address
  let w := readLimbs start.mem address
  ((((start.writeReg64 .x2 w.low).writeReg64 .x3 w.midLow).writeReg64 .x4 w.midHigh).writeReg64 .x5 w.high)
    |>.setPC (s.pc + 72#64)

structure TableGrant (s : State) : Prop where
  first : (prefixState s).mem.canRead (modulusAt s.pc) 8 = true
  second : (prefixState s).mem.canRead (modulusAt s.pc + 8#64) 8 = true
  third : (prefixState s).mem.canRead (modulusAt s.pc + 16#64) 8 = true
  fourth : (prefixState s).mem.canRead (modulusAt s.pc + 24#64) 8 = true

theorem constants_address (base : pword) : (constantsRegion base).base = modulusAt base := by
  unfold constantsRegion Crypto.Kzg.FrMul.ARM64.modulusRegion multiplyBase modulusAt
  change (base + _) + _ = base + _
  rw [BitVec.add_assoc]
  rfl

theorem table_grants {base : pword} (c : Invocation base) : TableGrant c.cpu := by
  have window (off : Nat) (fits : off + 8 ≤ 40) :
      (prefixState c.cpu).mem.canRead (modulusAt c.cpu.pc + BitVec.ofNat 64 off) 8 = true := by
    rw [c.pc, ← constants_address, prefix_memory, frameMem]
    exact writeWords_canRead _ _ _ _ _ _ (caller_region_read _ _ c.constantsValid c.readConstants _ _
      (by change off + 8 ≤ 40; exact fits))
  exact ⟨by simpa using window 0 (by decide), window 8 (by decide), window 16 (by decide), window 24 (by decide)⟩

attribute [local irreducible] prefixState

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem locate_effect (s : State) (grants : TableGrant s) :
    runDecoded locate (prefixState s) = located s := by
  have h0 := grants.first
  have h1 := grants.second
  have h2 := grants.third
  have h3 := grants.fourth
  rw [prefix_memory] at h0
  change (frameMem s 96#64).canRead (s.pc + 19496#64) 8 = true at h0
  rw [prefix_memory, modulusAt, BitVec.add_assoc] at h1 h2 h3
  change (frameMem s 96#64).canRead (s.pc + 19504#64) 8 = true at h1
  change (frameMem s 96#64).canRead (s.pc + 19512#64) 8 = true at h2
  change (frameMem s 96#64).canRead (s.pc + 19520#64) 8 = true at h3
  simp [locate, located, runDecoded, execInstWithSvc, execLdp, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized, State.writeReg, State.readReg,
    State.writeReg64, State.readReg64, State.setPC, State.advancePC, RegFile.write, RegFile.read,
    Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x15,
    readLimbs, modulusAt, prefix_pc, prefix_memory, arm64R2Offset, BitVec.add_assoc,
    h0, h1, h2, h3]

theorem located_regs_number {base : pword} (c : Invocation base) :
    numberRegs (located c.cpu) = FrFromDigest.digestWords c.cpu.mem (c.cpu.readReg64 .x1) := by
  have value := prefix_number c.cpu
  have preserved : numberRegs (located c.cpu) = numberRegs (prefixState c.cpu) := by
    simp [located, numberRegs, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  exact preserved.trans (value.trans (digest_preserved c))

theorem located_regs_modulus {base : pword} (c : Invocation base) :
    modulusRegs (located c.cpu) = modulusWords := by
  have loaded : modulusRegs (located c.cpu) = readLimbs (frameMem c.cpu 96#64) (modulusAt c.cpu.pc) := by
    simp [located, modulusRegs, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
      prefix_memory]
  have low := frame_word c _ c.constantsValid c.stackConstants 0 (by change 8 ≤ 40; decide)
  simp only [BitVec.add_zero] at low
  rw [loaded, c.pc, ← constants_address]
  unfold readLimbs
  rw [low, frame_word c _ c.constantsValid c.stackConstants 8 (by change 16 ≤ 40; decide),
    frame_word c _ c.constantsValid c.stackConstants 16 (by change 24 ≤ 40; decide),
    frame_word c _ c.constantsValid c.stackConstants 24 (by change 32 ≤ 40; decide)]
  exact c.constantsMatch

def compared (s : State) : State := runDecoded compareLimbs (located s)

def decided (s : State) : State := runDecoded [test] (compared s)

def Invocation.valid {base : pword} (c : Invocation base) : Prop :=
  digestValue (digestAt c.cpu.mem (c.cpu.readReg64 .x1)) < modulus

theorem before_effect {base : pword} (c : Invocation base) : runDecoded beforeTest c.cpu = compared c.cpu := by
  rw [beforeTest, run_append, run_append, prefix_effect c, locate_effect _ (table_grants c)]
  rfl

theorem decided_effect {base : pword} (c : Invocation base) :
    runDecoded (beforeTest ++ [test]) c.cpu = decided c.cpu := by rw [run_append, before_effect c]; rfl

theorem compare_pc {base : pword} (c : Invocation base) :
    (compared c.cpu).pc = base + 88#64 := by
  rw [show (compared c.cpu).pc = (located c.cpu).pc + 16#64 from (comparison_effect _).pc]
  change c.cpu.pc + 72#64 + 16#64 = _
  rw [c.pc, BitVec.add_assoc]
  rfl

theorem carry_accept {base : pword} (c : Invocation base) :
    (compared c.cpu).pstate.c = false ↔ c.valid := by
  have carry : (compared c.cpu).pstate.c = _ := (comparison_effect (located c.cpu)).carry
  rw [carry, located_regs_number c, located_regs_modulus c, Bool.not_eq_false', canonical_test]
  rfl

open Classical in
theorem decision_pc {base : pword} (c : Invocation base) :
    (decided c.cpu).pc = if c.valid then base + 92#64 else base + 152#64 := by
  classical
  rw [decided, test_effect, compare_pc c]
  by_cases accepts : c.valid
  · have carry := (carry_accept c).mpr accepts
    simp [carry, accepts, State.setPC, BitVec.add_assoc]
  · have carry : (compared c.cpu).pstate.c = true := by
      cases flag : (compared c.cpu).pstate.c
      · exact False.elim (accepts ((carry_accept c).mp flag))
      · rfl
    simp [carry, accepts, State.setPC, arm64RejectOffset, arm64CompareOffset, BitVec.add_assoc]

private theorem compared_effect (s : State) : Comparison (located s) (compared s) :=
  comparison_effect (located s)

attribute [local irreducible] compared

theorem decision_memory (s : State) : (decided s).mem = frameMem s 96#64 := by
  rw [decided, test_effect]
  change (compared s).mem = _
  exact (compared_effect s).memory.trans (prefix_memory s)

theorem decision_stack (s : State) : (decided s).sp = FrFromDigest.ARM64.locals s := by
  rw [decided, test_effect]
  change (compared s).sp = _
  exact (compared_effect s).stack.trans (prefix_stack s)

theorem decision_status (s : State) : (decided s).status = s.status := by
  rw [decided, test_effect]
  change (compared s).status = _
  exact (compared_effect s).status.trans (prefix_status s)

theorem decision_reg (s : State) (r : BitVec 5) :
    (decided s).readReg64 (.gpr r) = (located s).readReg64 (.gpr r) := by
  rw [decided, test_effect]
  change (compared s).readReg64 (.gpr r) = _
  simp only [State.readReg64, (compared_effect s).registers]

end Crypto.Kzg.FrFromBytes.ARM64
