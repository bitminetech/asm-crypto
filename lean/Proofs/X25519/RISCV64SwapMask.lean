import Proofs.X25519.RISCV64SailStep
import Proofs.X25519.ScalarBits

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def run (ops : List Op) (s : CPU) : CPU := ops.foldl (fun s op => op.step s) s

def selectAddress : List Op :=
  [scalar (.srli 5 19 6) 4, scalar (.slli 5 5 3) 2, scalar (.add 5 5 2) 2]

def scalarLoad : Op := scalar (.load .double 5 5 0) 4

def shiftLimb : Op := .shiftRight 5 5 19

def selectBit : Op := scalar (.andi 21 5 1) 4

def chooseMask : List Op := [scalar (.xor 20 20 21) 4, .core (.core (.core (.core (.sub 9 0 20))))]

def swapMaskCode : List Op :=
  selectAddress ++ [scalarLoad, shiftLimb, selectBit] ++ chooseMask

theorem mask_bytes :
    ((instructions.drop 58).take 8).mapM decodeChunk = some swapMaskCode := by decide +kernel

def limbAddress (s : CPU) (index : Nat) : BitVec 64 :=
  s.reg 2 + BitVec.ofNat 64 (8 * (index / 64))

private theorem choose_index (i : Fin 255) :
    ((BitVec.ofNat 64 i.val >>> (6 : Nat)) <<< (3 : Nat)) = BitVec.ofNat 64 (8 * (i.val / 64)) := by
  have n : i.val < 2 ^ 64 := by have := i.isLt; omega
  have m : 8 * (i.val / 64) < 2 ^ 64 := by have := i.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt n,
    Nat.mod_eq_of_lt m, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 8192 in
theorem address_effect (s : CPU) (i : Fin 255) (index : s.reg 19 = BitVec.ofNat 64 i.val) :
    let out := run selectAddress s
    out.reg 5 = limbAddress s i.val ∧ out.reg 19 = s.reg 19 ∧ out.reg 20 = s.reg 20 ∧
      out.reg 2 = s.reg 2 ∧ out.mem = s.mem ∧ out.pc = s.pc + 8 := by
  have effect : (run selectAddress s).reg 5 =
      (s.reg 19 >>> (6 : Nat) <<< (3 : Nat)) + s.reg 2 := by
    simp (config := {decide := true}) [selectAddress, run, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]
  have address : (run selectAddress s).reg 5 = limbAddress s i.val := by
    rw [effect, index, choose_index, limbAddress, BitVec.add_comm]
  refine ⟨address, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [selectAddress, run, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem bit_effect (s : CPU) (i : Fin 255) (key : Nat)
    (index : s.reg 19 = BitVec.ofNat 64 i.val) (limb : s.reg 5 = scalarLimb key (i.val / 64)) :
    let out := selectBit.step (shiftLimb.step s)
    out.reg 21 = BitVec.ofNat 64 (key.testBit i.val).toNat ∧
      out.reg 19 = s.reg 19 ∧ out.reg 20 = s.reg 20 ∧ out.reg 2 = s.reg 2 ∧
      out.mem = s.mem ∧ out.pc = s.pc + 8 := by
  have count : ((s.reg 19).setWidth 6).toNat = i.val % 64 := by
    rw [index, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val < 2^64)]
  have lowBit : (s.reg 5 >>> ((s.reg 19).setWidth 6).toNat).getLsbD 0 = key.testBit i.val := by
    rw [count, limb, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact scalar_bit key i
  have masked : (s.reg 5 >>> ((s.reg 19).setWidth 6).toNat) &&& 1#64 =
      BitVec.ofNat 64 (key.testBit i.val).toNat := by
    rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, lowBit]
    cases key.testBit i.val <;> rfl
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
  · change (((s.advance 4).put 5 (s.reg 5 >>> ((s.reg 19).setWidth 6).toNat)).advance 4 |>.put
      21 ((shiftLimb.step s).reg 5 &&& 1#64)).reg 21 = _
    simpa [shiftLimb, Op.step, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance] using masked
  · simp (config := {decide := true}) [selectBit, shiftLimb, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]
  · simp (config := {decide := true}) [selectBit, shiftLimb, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]
  · simp (config := {decide := true}) [selectBit, shiftLimb, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]
  · change s.pc + 4 + 4 = _
    rw [BitVec.add_assoc]
    rfl

set_option maxRecDepth 8192 in
theorem mask_effect (s : CPU) (previous current : Bool)
    (old : s.reg 20 = BitVec.ofNat 64 previous.toNat) (next : s.reg 21 = BitVec.ofNat 64 current.toNat) :
    let out := run chooseMask s
    out.reg 9 = (if previous != current then BitVec.allOnes 64 else 0#64) ∧
      out.reg 21 = s.reg 21 ∧ out.reg 19 = s.reg 19 ∧ out.reg 2 = s.reg 2 ∧
      out.mem = s.mem ∧ out.pc = s.pc + 8 := by
  cases previous <;> cases current <;>
    simp (config := {decide := true}) [chooseMask, run, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]
      at old next ⊢ <;> simp [old, next]

private theorem run_append (first second : List Op) (s : CPU) :
    run (first ++ second) s = run second (run first s) := by
  simp [run, List.foldl_append]

theorem scalar_load_effect (s : CPU) :
    scalarLoad.step s = (s.advance 4).put 5 (s.mem.read64 (s.reg 5)) := by
  change (s.advance 4).put 5 (s.mem.read64 (s.reg 5 + 0#64)) = _
  rw [BitVec.add_zero]

attribute [local irreducible] run

set_option maxRecDepth 8192 in
theorem swap_mask_effect (s : CPU) (i : Fin 255) (key : Nat) (previous : Bool)
    (index : s.reg 19 = BitVec.ofNat 64 i.val)
    (old : s.reg 20 = BitVec.ofNat 64 previous.toNat)
    (word : s.mem.read64 (limbAddress s i.val) = scalarLimb key (i.val / 64)) :
    let out := run swapMaskCode s
    out.reg 9 = (if previous != key.testBit i.val then BitVec.allOnes 64 else 0#64) ∧
      out.reg 21 = BitVec.ofNat 64 (key.testBit i.val).toNat ∧ out.reg 19 = s.reg 19 ∧
      out.reg 2 = s.reg 2 ∧ out.mem = s.mem ∧ out.pc = s.pc + 28 := by
  let addressed := run selectAddress s
  let loaded := scalarLoad.step addressed
  let selected := selectBit.step (shiftLimb.step loaded)
  obtain ⟨addr, counter, prior, stack, mem, startPC⟩ := address_effect s i index
  have loadedIndex : loaded.reg 19 = BitVec.ofNat 64 i.val := by
    dsimp only [loaded]
    rw [scalar_load_effect]
    simpa [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]
      using counter.trans index
  have loadedWord : loaded.reg 5 = scalarLimb key (i.val / 64) := by
    dsimp only [loaded]
    rw [scalar_load_effect]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_true]
    change addressed.mem.read64 (addressed.reg 5) = _
    rw [show addressed.reg 5 = limbAddress s i.val from addr, show addressed.mem = s.mem from mem, word]
  have loadedPrior : loaded.reg 20 = s.reg 20 := by
    dsimp only [loaded]
    rw [scalar_load_effect]
    simpa [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance] using prior
  have loadedPC : loaded.pc = s.pc + 12 := by
    dsimp only [loaded]
    rw [scalar_load_effect]
    change addressed.pc + 4 = _
    rw [show addressed.pc = s.pc + 8 from startPC, BitVec.add_assoc]
    rfl
  have loadedStack : loaded.reg 2 = s.reg 2 := by
    dsimp only [loaded]
    rw [scalar_load_effect]
    simpa [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance] using stack
  have loadedMem : loaded.mem = s.mem := by
    dsimp only [loaded]
    rw [scalar_load_effect]
    exact mem
  obtain ⟨bit, bitIndex, bitPrior, bitStack, bitMem, bitPC⟩ :=
    bit_effect loaded i key loadedIndex loadedWord
  obtain ⟨mask, bitKeep, indexKeep, stackKeep, memoryKeep, finalPC⟩ :=
    mask_effect selected previous (key.testBit i.val) (bitPrior.trans (loadedPrior.trans old)) bit
  have whole : run swapMaskCode s = run chooseMask selected := by
    simp only [swapMaskCode, run_append]
    change run chooseMask (run [scalarLoad, shiftLimb, selectBit] addressed) = _
    congr 1
    unfold run
    rfl
  dsimp only
  rw [whole]
  have counter := bitIndex.trans (loadedIndex.trans index.symm)
  refine ⟨mask, bitKeep.trans bit, indexKeep.trans counter,
    stackKeep.trans (bitStack.trans loadedStack), memoryKeep.trans (bitMem.trans loadedMem), ?_⟩
  rw [finalPC, show selected.pc = loaded.pc + 8 from bitPC, loadedPC, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Crypto.X25519.Ladder.RISCV64
