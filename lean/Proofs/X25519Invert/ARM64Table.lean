import Proofs.X25519Invert.ARM64Control

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def setTableBase : Arm64.Instr := .adr false .x9 0x454

def selectLimb : Arm64.Instr := .bitfield .W64 .UBFM .x10 .x20 6 63

def tableOperand : Arm64.AddrMode := .RegOffset .x9 .x10 .UXTX 3

def readLimb : Arm64.Instr := .ldr .W64 .X64 false .x9 tableOperand

def beforeExponentBranch : List Arm64.Instr := [setTableBase, selectLimb, readLimb]

def tableAddress (s : Arm64.State) (index : Nat) : BitVec 64 :=
  s.pc + 0x454#64 + BitVec.ofNat 64 (8 * (index / 64))

theorem set_table_base_effect (s : Arm64.State) :
    execute setTableBase s = (s.writeReg64 .x9 (s.pc + 0x454#64)).advancePC := rfl

theorem select_limb_effect (s : Arm64.State) :
    execute selectLimb s = (s.writeReg64 .x10 (s.readReg64 .x20 >>> 6)).advancePC := rfl

theorem read_limb_effect (s : Arm64.State) (address : BitVec 64)
    (ea : (Arm64.evalAddrMode s tableOperand).1 = address)
    (read : s.mem.canRead address 8 = true) :
    execute readLimb s = (s.writeReg64 .x9 (s.mem.read64 address)).advancePC := by
  have aligned : Arm64.checkAddrSPAligned s tableOperand = true := rfl
  have absent : (Arm64.evalAddrMode s tableOperand).2 = none := rfl
  have operands : Arm64.evalAddrMode s tableOperand = (address, none) :=
    Prod.ext ea absent
  simp [execute, readLimb, Arm64.execInstWithSvc, Arm64.execLdr, aligned, operands, read,
    Arm64.Memory.readSized, Arm64.MemWidth.bytes, Arm64.State.writeReg]

theorem table_prefix_effect (s : Arm64.State) {index : Nat} (range : index < 255)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 index)
    (read : s.mem.canRead (tableAddress s index) 8 = true)
    (word : s.mem.read64 (tableAddress s index) = exponentWord (index / 64)) :
    let out := runDecoded beforeExponentBranch s
    out.readReg64 .x20 = BitVec.ofNat 64 index ∧
      out.readReg64 .x9 = exponentWord (index / 64) ∧ out.pc = s.pc + 12#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let addressed := execute setTableBase s
  let indexed := execute selectLimb addressed
  let ready := execute readLimb indexed
  have aBase : addressed.readReg64 .x9 = s.pc + 0x454#64 := by
    dsimp only [addressed]
    rw [set_table_base_effect, reg_advance]
    rfl
  have aCounter : addressed.readReg64 .x20 = BitVec.ofNat 64 index := by
    dsimp only [addressed]
    rw [set_table_base_effect, reg_advance]
    exact counter
  have indexWord : BitVec.ofNat 64 index >>> 6 = BitVec.ofNat 64 (index / 64) := by
    apply BitVec.eq_of_toNat_eq
    have hi : index < 2 ^ 64 := by omega
    have hq : index / 64 < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hq]
  have iBase : indexed.readReg64 .x9 = s.pc + 0x454#64 := by
    dsimp only [indexed]
    rw [select_limb_effect, reg_advance]
    exact aBase
  have iLimb : indexed.readReg64 .x10 = BitVec.ofNat 64 (index / 64) := by
    dsimp only [indexed]
    rw [select_limb_effect, reg_advance]
    change (addressed.readReg64 .x20) >>> 6 = _
    rw [aCounter, indexWord]
  have effective : (Arm64.evalAddrMode indexed tableOperand).1 = tableAddress s index := by
    change indexed.readReg64 .x9 + (indexed.readReg64 .x10 <<< 3) = _
    rw [iBase, iLimb, tableAddress]
    have scaled : BitVec.ofNat 64 (index / 64) <<< 3 = BitVec.ofNat 64 (8 * (index / 64)) := by
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      change BitVec.ofNat 64 (index / 64) * BitVec.ofNat 64 8 = _
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    rw [scaled]
  have memory : indexed.mem = s.mem := by
    dsimp only [indexed, addressed]
    rw [select_limb_effect, set_table_base_effect]
    rfl
  have loaded := read_limb_effect indexed _ effective (memory.symm ▸ read)
  have current : ready.readReg64 .x20 = BitVec.ofNat 64 index := by
    dsimp only [ready]
    rw [loaded, reg_advance]
    change indexed.readReg64 .x20 = _
    dsimp only [indexed]
    rw [select_limb_effect, reg_advance]
    exact aCounter
  have fetched : ready.readReg64 .x9 = exponentWord (index / 64) := by
    dsimp only [ready]
    rw [loaded, reg_advance]
    change indexed.mem.read64 (tableAddress s index) = _
    rw [memory, word]
  have location : ready.pc = s.pc + 12#64 := by
    dsimp only [ready]
    rw [loaded, pc_advance]
    change indexed.pc + 4 = _
    dsimp only [indexed]
    rw [select_limb_effect, pc_advance]
    change addressed.pc + 4 + 4 = _
    dsimp only [addressed]
    rw [set_table_base_effect, pc_advance]
    change s.pc + 4 + 4 + 4 = _
    simp [BitVec.add_assoc]
  refine ⟨current, fetched, location, ?_, ?_, ?_⟩
  · change ready.mem = s.mem
    dsimp only [ready]
    rw [loaded]
    exact memory
  · change ready.sp = s.sp
    dsimp only [ready]
    rw [loaded]
    change indexed.sp = s.sp
    dsimp only [indexed, addressed]
    rw [select_limb_effect, set_table_base_effect]
    rfl
  · change ready.status = s.status
    dsimp only [ready]
    rw [loaded]
    change indexed.status = s.status
    dsimp only [indexed, addressed]
    rw [select_limb_effect, set_table_base_effect]
    rfl

theorem table_branch (s : Arm64.State) {index : Nat} (range : index < 255)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 index)
    (read : s.mem.canRead (tableAddress s index) 8 = true)
    (word : s.mem.read64 (tableAddress s index) = exponentWord (index / 64)) :
    (runDecoded exponentTest s).pc =
      if exponent.testBit index then s.pc + 20#64 else s.pc + 36#64 := by
  let ready := runDecoded beforeExponentBranch s
  obtain ⟨current, fetched, location, _, _, _⟩ := table_prefix_effect s range counter read word
  change (execute skipProduct (execute variableShift ready)).pc = _
  rw [exponent_branch ready range current fetched, location]
  simp [BitVec.add_assoc]

end Crypto.X25519.Invert.ARM64
