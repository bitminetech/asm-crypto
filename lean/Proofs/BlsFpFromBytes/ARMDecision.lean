import Proofs.BlsFpFromBytes.ARMStart

namespace Crypto.BlsFpFromBytes.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpCanonical.ARM64 (locals)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead)
open Crypto.Poly1305.ARM64 (run_append)

def modulusAt (base : Word) : Word := base + BitVec.ofNat 64 arm64PoolDelta

private def loadModulusThenPC (s : State) (address nextPC : Word) : State :=
  let start := s.writeReg64 .x15 address
  let w := readWords start.mem address
  let low := ((start.writeReg64 .x2 w.w0).writeReg64 .x3 w.w1).writeReg64 .x4 w.w2
  let high := ((low.writeReg64 .x5 w.w3).writeReg64 .x6 w.w4).writeReg64 .x7 w.w5
  high.setPC nextPC

def loadModulus (s : State) (address nextPC : Word) : State :=
  { s with regs := (loadModulusThenPC s address nextPC).regs, pc := nextPC }

private theorem loadModulus_standard (s : State) (address nextPC : Word) :
    loadModulus s address nextPC = loadModulusThenPC s address nextPC := by
  cases s
  rfl

def located (s : State) : State :=
  loadModulus (prefixState s) (modulusAt s.pc) (s.pc + 88#64)

structure TableGrant (s : State) : Prop where
  first : (prefixState s).mem.canRead (modulusAt s.pc) 8 = true
  second : (prefixState s).mem.canRead (modulusAt s.pc + 8#64) 8 = true
  third : (prefixState s).mem.canRead (modulusAt s.pc + 16#64) 8 = true
  fourth : (prefixState s).mem.canRead (modulusAt s.pc + 24#64) 8 = true
  fifth : (prefixState s).mem.canRead (modulusAt s.pc + 32#64) 8 = true
  sixth : (prefixState s).mem.canRead (modulusAt s.pc + 40#64) 8 = true

theorem constants_address (base : Word) : (constantsRegion base).base = modulusAt base := by
  unfold constantsRegion Crypto.BlsFpMul.ARM64.modulusRegion multiplyBase modulusAt
  change (base + _) + _ = base + _
  rw [BitVec.add_assoc]
  rfl

theorem table_grants {base : Word} (c : Invocation base) : TableGrant c.cpu := by
  have window (off : Nat) (fits : off + 8 ≤ 56) :
      (prefixState c.cpu).mem.canRead (modulusAt c.cpu.pc + BitVec.ofNat 64 off) 8 = true := by
    rw [c.pc, ← constants_address, prefix_memory, frameMem]
    exact writeWords_canRead _ _ _ _ _ _ (caller_region_read _ _ c.constantsValid c.readConstants _ _
      (by change off + 8 ≤ 56; exact fits))
  exact ⟨by simpa using window 0 (by decide), window 8 (by decide), window 16 (by decide), window 24 (by decide),
    window 32 (by decide), window 40 (by decide)⟩

attribute [local irreducible] prefixState

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem locate_from (t : State) (base : Word) (pc : t.pc = base + 72#64)
    (h0 : t.mem.canRead (base + 55384#64) 8 = true)
    (h1 : t.mem.canRead (base + 55392#64) 8 = true)
    (h2 : t.mem.canRead (base + 55400#64) 8 = true)
    (h3 : t.mem.canRead (base + 55408#64) 8 = true)
    (h4 : t.mem.canRead (base + 55416#64) 8 = true)
    (h5 : t.mem.canRead (base + 55424#64) 8 = true) :
    runDecoded locate t = loadModulus t (modulusAt base) (base + 88#64) := by
  rw [loadModulus_standard]
  simp [locate, loadModulusThenPC, runDecoded, execInstWithSvc, execLdp, checkAddrSPAligned,
    AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized, State.writeReg, State.readReg,
    State.writeReg64, State.readReg64, State.setPC, State.advancePC, RegFile.write, RegFile.read,
    Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x15,
    readWords, modulusAt, pc, arm64PoolDelta, BitVec.add_assoc, h0, h1, h2, h3, h4, h5]

theorem locate_effect (s : State) (grants : TableGrant s) :
    runDecoded locate (prefixState s) = located s := by
  have h0 := grants.first
  have h1 := grants.second
  have h2 := grants.third
  have h3 := grants.fourth
  have h4 := grants.fifth
  have h5 := grants.sixth
  rw [modulusAt] at h0
  rw [modulusAt, BitVec.add_assoc] at h1 h2 h3 h4 h5
  exact locate_from (prefixState s) s.pc (prefix_pc s) h0 h1 h2 h3 h4 h5

private theorem loadModulus_number (s : State) (address nextPC : Word) :
    numberRegs (loadModulus s address nextPC) = numberRegs s := by
  simp [loadModulus, loadModulusThenPC, numberRegs, State.readReg64, State.writeReg64,
    State.setPC, RegFile.read, RegFile.write]

private theorem loadModulus_inputs (s : State) (address nextPC : Word) :
    modulusRegs (loadModulus s address nextPC) = readWords s.mem address := by
  simp [loadModulus, loadModulusThenPC, modulusRegs, State.readReg64, State.writeReg64,
    State.setPC, RegFile.read, RegFile.write]

private theorem loadModulus_destination (s : State) (address nextPC : Word) :
    (loadModulus s address nextPC).readReg64 .x19 = s.readReg64 .x19 := by
  simp [loadModulus, loadModulusThenPC, State.setPC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, Reg.x19, Reg.x15, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7]

private theorem loadModulus_address (s : State) (address nextPC : Word) :
    (loadModulus s address nextPC).readReg64 .x15 = address := by
  simp [loadModulus, loadModulusThenPC, State.setPC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, Reg.x15, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7]

theorem located_regs_number {base : Word} (c : Invocation base) :
    numberRegs (located c.cpu) = reverseWords (readWords c.cpu.mem (inputRegion c.cpu).base) :=
  (loadModulus_number (prefixState c.cpu) (modulusAt c.cpu.pc) (c.cpu.pc + 88#64)).trans (prefix_source c)

theorem located_regs_modulus {base : Word} (c : Invocation base) :
    modulusRegs (located c.cpu) = modulusWords := by
  have loaded : modulusRegs (located c.cpu) = readWords (frameMem c.cpu 96#64) (modulusAt c.cpu.pc) := by
    rw [located, loadModulus_inputs, prefix_memory]
  have apart : (stackRegion c.cpu).Disjoint (constantsRegion base) :=
    fun p hit => c.separated p (.inl hit.1) (.inr (.inr (.inl hit.2)))
  rw [loaded, c.pc, ← constants_address, frame_words c _ c.constantsValid apart (by change 48 ≤ 56; decide)]
  exact c.constantsMatch

theorem located_destination (s : State) : (located s).readReg64 .x19 = s.readReg64 .x0 :=
  (loadModulus_destination (prefixState s) (modulusAt s.pc) (s.pc + 88#64)).trans (prefix_reg s)

theorem located_constants (s : State) : (located s).readReg64 .x15 = modulusAt s.pc :=
  loadModulus_address (prefixState s) (modulusAt s.pc) (s.pc + 88#64)

def compared (s : State) : State := runDecoded compareLimbs (located s)

def decided (s : State) : State := runDecoded [test] (compared s)

theorem before_effect {base : Word} (c : Invocation base) : runDecoded beforeTest c.cpu = compared c.cpu := by
  rw [beforeTest, run_append, run_append, prefix_effect c, locate_effect _ (table_grants c)]
  rfl

theorem decided_effect {base : Word} (c : Invocation base) :
    runDecoded (beforeTest ++ [test]) c.cpu = decided c.cpu := by rw [run_append, before_effect c]; rfl

theorem compare_pc {base : Word} (c : Invocation base) :
    (compared c.cpu).pc = base + 112#64 := by
  rw [show (compared c.cpu).pc = (located c.cpu).pc + 24#64 from (comparison_effect _).pc]
  change c.cpu.pc + 88#64 + 24#64 = _
  rw [c.pc, BitVec.add_assoc]
  rfl

theorem carry_accept {base : Word} (c : Invocation base) :
    (compared c.cpu).pstate.c = false ↔ c.valid := by
  have carry : (compared c.cpu).pstate.c = _ := (comparison_effect (located c.cpu)).carry
  rw [carry, located_regs_number c, located_regs_modulus c, Bool.not_eq_false', BlsFpFromBytes.compared]
  unfold Invocation.valid Invocation.bytes
  rw [input_words_value]

open Classical in
theorem decision_pc {base : Word} (c : Invocation base) :
    (decided c.cpu).pc = if c.valid then base + 116#64 else base + 180#64 := by
  classical
  rw [decided, test_effect, compare_pc c]
  by_cases accepts : c.valid
  · have carry := (carry_accept c).mpr accepts
    simp [carry, accepts, State.setPC, BitVec.add_assoc]
  · have carry : (compared c.cpu).pstate.c = true := by
      cases flag : (compared c.cpu).pstate.c
      · exact False.elim (accepts ((carry_accept c).mp flag))
      · rfl
    simp [carry, accepts, State.setPC, BitVec.add_assoc]

private theorem compared_effect (s : State) : Comparison (located s) (compared s) :=
  comparison_effect (located s)

attribute [local irreducible] compared

private theorem test_registers (s : State) :
    (runDecoded [test] s).regs = s.regs := by
  rw [test_effect]
  rfl

private theorem test_stack (s : State) :
    (runDecoded [test] s).sp = s.sp := by
  rw [test_effect]
  rfl

private theorem test_memory (s : State) :
    (runDecoded [test] s).mem = s.mem := by
  rw [test_effect]
  rfl

private theorem test_status (s : State) :
    (runDecoded [test] s).status = s.status := by
  rw [test_effect]
  rfl

private theorem loadModulus_stack (s : State) (address nextPC : Word) :
    (loadModulus s address nextPC).sp = s.sp := by
  cases s
  rfl

private theorem loadModulus_memory (s : State) (address nextPC : Word) :
    (loadModulus s address nextPC).mem = s.mem := by
  cases s
  rfl

private theorem loadModulus_status (s : State) (address nextPC : Word) :
    (loadModulus s address nextPC).status = s.status := by
  cases s
  rfl

theorem located_stack (s : State) : (located s).sp = (prefixState s).sp :=
  loadModulus_stack (prefixState s) (modulusAt s.pc) (s.pc + 88#64)

private theorem located_memory (s : State) : (located s).mem = (prefixState s).mem :=
  loadModulus_memory (prefixState s) (modulusAt s.pc) (s.pc + 88#64)

private theorem located_status (s : State) : (located s).status = (prefixState s).status :=
  loadModulus_status (prefixState s) (modulusAt s.pc) (s.pc + 88#64)

theorem decision_memory (s : State) : (decided s).mem = frameMem s 96#64 := by
  unfold decided
  rw [test_memory, (compared_effect s).memory, located_memory, prefix_memory]

theorem decision_stack (s : State) : (decided s).sp = locals s := by
  unfold decided
  rw [test_stack, (compared_effect s).stack, located_stack, prefix_stack]

theorem decision_status (s : State) : (decided s).status = s.status := by
  unfold decided
  rw [test_status, (compared_effect s).status, located_status, prefix_status]

theorem decision_reg (s : State) (r : BitVec 5) :
    (decided s).readReg64 (.gpr r) = (located s).readReg64 (.gpr r) := by
  unfold decided
  simp only [State.readReg64, test_registers, (compared_effect s).registers]

end Crypto.BlsFpFromBytes.ARM64
