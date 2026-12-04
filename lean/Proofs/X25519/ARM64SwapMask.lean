import Proofs.X25519.ARM64Calls
import Proofs.X25519.ScalarBits

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt run_append)

def setupIndex : List Arm64.Instr :=
  [.bitfield .W64 .UBFM .x9 .x21 6 63, .addSubImm .W64 .ADD .x10 .sp 0 false]

def scalarOperand : Arm64.AddrMode := .RegOffset .x10 .x9 .UXTX 3

def fetchLimb : Arm64.Instr := .ldr .W64 .X64 false .x10 scalarOperand

def selectBit : List Arm64.Instr :=
  [.dataProc2 .W64 .LSRV .x10 .x10 .x21, .logicalImm .W64 .AND .x23 .x10 1]

def chooseSwap : List Arm64.Instr :=
  [.logicalShift .W64 .EOR .x22 .x22 .x23 .LSL 0,
   .addSubShift .W64 .SUB .x19 .xzr .x22 .LSL 0]

def swapMaskCode := setupIndex ++ [fetchLimb] ++ selectBit ++ chooseSwap

set_option maxRecDepth 8192 in
theorem swapMask_exact :
    ((instructions.drop 32).take 7).mapM Crypto.Keccak256.ARM64.decodeChunk = some swapMaskCode := by
  decide +kernel

def limbAddress (s : Arm64.State) (index : Nat) : BitVec 64 :=
  s.sp + BitVec.ofNat 64 (8 * (index / 64))

theorem setupIndex_effect (s : Arm64.State) :
    let out := runDecoded setupIndex s
    out.readReg64 .x9 = s.readReg64 .x21 >>> (6 : Nat) ∧ out.readReg64 .x10 = s.sp ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.sp = s.sp ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.pc = s.pc + 8 := by
  simp (config := {decide := true}) [setupIndex, runDecoded, Arm64.execInstWithSvc, Arm64.execBitfield,
    Arm64.evalBitfield, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9,
    Arm64.Reg.x10, Arm64.Reg.x21, BitVec.add_assoc]

theorem effective_address (s : Arm64.State) {i : Fin 255}
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    (Arm64.evalAddrMode (runDecoded setupIndex s) scalarOperand).1 = limbAddress s i.val := by
  obtain ⟨index, stack, _, _, _, _, _, _⟩ := setupIndex_effect s
  change (runDecoded setupIndex s).readReg64 .x10 + ((runDecoded setupIndex s).readReg64 .x9 <<< 3) = _
  rw [index, stack, counter, limbAddress]
  have hi : i.val < 2 ^ 64 := by have := i.isLt; omega
  have hq : 8 * (i.val / 64) < 2 ^ 64 := by have := i.isLt; omega
  apply congrArg (s.sp + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem fetchLimb_effect (s : Arm64.State) (address : BitVec 64)
    (ea : (Arm64.evalAddrMode s scalarOperand).1 = address) (read : s.mem.canRead address 8 = true) :
    execute fetchLimb s = (s.writeReg64 .x10 (s.mem.read64 address)).advancePC := by
  have aligned : Arm64.checkAddrSPAligned s scalarOperand = true := rfl
  have absent : (Arm64.evalAddrMode s scalarOperand).2 = none := rfl
  have operands : Arm64.evalAddrMode s scalarOperand = (address, none) := Prod.ext ea absent
  simp [execute, fetchLimb, Arm64.execInstWithSvc, Arm64.execLdr, aligned, operands, read,
    Arm64.Memory.readSized, Arm64.MemWidth.bytes, Arm64.State.writeReg]

theorem selectBit_effect (s : Arm64.State) (scalar : Nat) (i : Fin 255)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (source : s.readReg64 .x10 = scalarLimb scalar (i.val / 64)) :
    let out := runDecoded selectBit s
    out.readReg64 .x23 = BitVec.ofNat 64 (scalar.testBit i.val).toNat ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.sp = s.sp ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.pc = s.pc + 8 := by
  have shifted : (s.readReg64 .x10 >>> ((s.readReg64 .x21).toNat % 64)).getLsbD 0 =
      scalar.testBit i.val := by
    have bounded : i.val < 2 ^ 64 := by have := i.isLt; omega
    rw [BitVec.getLsbD_ushiftRight, Nat.add_zero, source, counter, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bounded]
    exact scalar_bit scalar i
  simp (config := {decide := true}) [selectBit, runDecoded, Arm64.execInstWithSvc, Arm64.execDataProc2,
    Arm64.execLogicalImm, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x10, Arm64.Reg.x21, Arm64.Reg.x23,
    BitVec.add_assoc, BitVec.and_one_eq_setWidth_ofBool_getLsbD] at shifted ⊢
  change (BitVec.ofBool
      ((s.regs.regs 10#5 >>> ((s.regs.regs 21#5).toNat % 64)).getLsbD 0)).setWidth 64 = _
  rw [BitVec.getLsbD_ushiftRight, Nat.add_zero, shifted]
  cases scalar.testBit i.val <;> rfl

theorem chooseSwap_effect (s : Arm64.State) (previous bit : Bool)
    (old : s.readReg64 .x22 = BitVec.ofNat 64 previous.toNat)
    (current : s.readReg64 .x23 = BitVec.ofNat 64 bit.toNat) :
    let out := runDecoded chooseSwap s
    out.readReg64 .x19 = (if previous != bit then BitVec.allOnes 64 else 0#64) ∧
      out.readReg64 .x23 = s.readReg64 .x23 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.sp = s.sp ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.pc = s.pc + 8 := by
  cases previous <;> cases bit <;>
    simp (config := {decide := true}) [chooseSwap, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubShift, Arm64.evalAddSub, addWithCarry64_sub, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x19, Arm64.Reg.x22, Arm64.Reg.x23,
      BitVec.add_assoc] at old current ⊢ <;>
    simp [old, current]

private theorem setup_keeps_destination (s : Arm64.State) :
    (runDecoded setupIndex s).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [setupIndex, runDecoded, Arm64.execInstWithSvc, Arm64.execBitfield,
    Arm64.evalBitfield, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9,
    Arm64.Reg.x10, Arm64.Reg.x20]

private theorem select_keeps_destination (s : Arm64.State) :
    (runDecoded selectBit s).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [selectBit, runDecoded, Arm64.execInstWithSvc, Arm64.execDataProc2,
    Arm64.execLogicalImm, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x10, Arm64.Reg.x20, Arm64.Reg.x23]

private theorem choose_keeps_destination (s : Arm64.State) :
    (runDecoded chooseSwap s).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [chooseSwap, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x22]

theorem swapMask_destination (s : Arm64.State) (i : Fin 255)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (readable : s.mem.canRead (limbAddress s i.val) 8 = true) :
    (runDecoded swapMaskCode s).readReg64 .x20 = s.readReg64 .x20 := by
  let positioned := runDecoded setupIndex s
  let loaded := execute fetchLimb positioned
  have memory : positioned.mem = s.mem := (setupIndex_effect s).2.2.2.2.2.1
  have effective := fetchLimb_effect positioned _ (effective_address s counter) (memory.symm ▸ readable)
  simp only [swapMaskCode, run_append, choose_keeps_destination, select_keeps_destination]
  change loaded.readReg64 .x20 = _
  dsimp only [loaded]
  rw [effective, reg_advance]
  exact setup_keeps_destination s

/-- The indexed load depends on the public loop counter. The returned mask
is the XOR of the previous and current clamped scalar bits, expanded to a word. -/
theorem swapMask_effect (s : Arm64.State) (scalar : Nat) (i : Fin 255) (previous : Bool)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (old : s.readReg64 .x22 = BitVec.ofNat 64 previous.toNat)
    (readable : s.mem.canRead (limbAddress s i.val) 8 = true)
    (source : s.mem.read64 (limbAddress s i.val) = scalarLimb scalar (i.val / 64)) :
    let out := runDecoded swapMaskCode s
    out.readReg64 .x19 = (if previous != scalar.testBit i.val then BitVec.allOnes 64 else 0#64) ∧
      out.readReg64 .x23 = BitVec.ofNat 64 (scalar.testBit i.val).toNat ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.sp = s.sp ∧ out.mem = s.mem ∧
      out.status = s.status ∧ out.pc = s.pc + 28 := by
  let prepared := runDecoded setupIndex s
  let loaded := execute fetchLimb prepared
  let selected := runDecoded selectBit loaded
  obtain ⟨_, _, counter0, old0, sp0, mem0, status0, pc0⟩ := setupIndex_effect s
  have load := fetchLimb_effect prepared _ (effective_address s counter) (mem0.symm ▸ readable)
  have beforeSelect : loaded.readReg64 .x21 = BitVec.ofNat 64 i.val := by
    dsimp only [loaded]
    rw [load, reg_advance]
    exact counter0.trans counter
  have value : loaded.readReg64 .x10 = scalarLimb scalar (i.val / 64) := by
    dsimp only [loaded]
    rw [load, reg_advance]
    change prepared.mem.read64 (limbAddress s i.val) = _
    rw [mem0, source]
  have x21 : loaded.readReg64 .x21 = s.readReg64 .x21 := by
    dsimp only [loaded]
    rw [load, reg_advance]
    exact counter0
  have x22 : loaded.readReg64 .x22 = s.readReg64 .x22 := by
    dsimp only [loaded]
    rw [load, reg_advance]
    exact old0
  have sp : loaded.sp = s.sp := by
    dsimp only [loaded]
    rw [load]
    exact sp0
  have mem : loaded.mem = s.mem := by
    dsimp only [loaded]
    rw [load]
    exact mem0
  have status : loaded.status = s.status := by
    dsimp only [loaded]
    rw [load]
    exact status0
  have pc : loaded.pc = s.pc + 12 := by
    dsimp only [loaded]
    rw [load, pc_advance]
    change prepared.pc + 4 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  obtain ⟨bit, x21', x22', sp', mem', status', pc'⟩ :=
    selectBit_effect loaded scalar i beforeSelect value
  obtain ⟨mask, bit', x21'', sp'', mem'', status'', pc''⟩ :=
    chooseSwap_effect selected previous (scalar.testBit i.val) (x22'.trans (x22.trans old)) bit
  simp only [swapMaskCode, run_append]
  change (runDecoded chooseSwap selected).readReg64 .x19 = _ ∧ _
  refine ⟨mask, bit'.trans bit, x21''.trans (x21'.trans x21),
    sp''.trans (sp'.trans sp), mem''.trans (mem'.trans mem), status''.trans (status'.trans status), ?_⟩
  change (runDecoded chooseSwap selected).pc = s.pc + 28
  have chosenPC : (runDecoded chooseSwap selected).pc = selected.pc + 8 := pc''
  have selectedPC : selected.pc = loaded.pc + 8 := pc'
  rw [chosenPC, selectedPC, pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Crypto.X25519.Ladder.ARM64
