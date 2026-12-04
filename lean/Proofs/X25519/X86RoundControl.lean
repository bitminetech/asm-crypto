import Proofs.X25519.X86SwapData
import Proofs.X25519.X86Latch

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov)
open Crypto.X25519Cswap (maskWord)

def swapMaskCode : List Instr :=
  (indexCode ++ wordCode) ++ [shiftLimb, maskBit] ++ [xorPrevious, copyMask, negateMask]

def rememberBit : Instr := ⟨.mov .q (.reg .r13) (.reg .r14), 3⟩

set_option maxRecDepth 16384 in
theorem remember_bytes : decodeAt 303 = some rememberBit := by decide +kernel

theorem remember_effect (s : Cpu) (live : s.ms = none) :
    step rememberBit s = {s with
      regs := s.regs.set .r13 (s.regs.get .r14)
      rip := s.rip + 3} := by
  have full (w : Val) : w &&& Size.q.mask = w := BitVec.and_allOnes
  rw [rememberBit, step_mov s _ _ _ live rfl rfl]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, full]

set_option maxHeartbeats 1400000 in
theorem swap_mask_effect (s : Cpu) (live : s.ms = none) (scalar : Nat) (i : Fin 255) (previous : Bool)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (old : s.regs.get .r13 = BitVec.ofNat 64 previous.toNat)
    (limb : s.readMem .q (limbAddress s i.val) = scalarLimb scalar (i.val / 64)) :
    let out := execute swapMaskCode s
    out.regs.get .rbx = maskWord (previous != scalar.testBit i.val) ∧
      out.regs.get .r14 = BitVec.ofNat 64 (scalar.testBit i.val).toNat ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 30 := by
  let load := execute (indexCode ++ wordCode) s
  let current := step maskBit (step shiftLimb load)
  obtain ⟨value, count, oldAtLoad, stackAtLoad, memAtLoad, liveAtLoad, pcAtLoad⟩ :=
    read_scalar_limb s live scalar i index limb
  have selected := selected_bit load liveAtLoad scalar i value count
  have regs : current.regs = load.regs.set .r14 (BitVec.ofNat 64 (scalar.testBit i.val).toNat) :=
    congrArg Prod.fst selected
  have curLive : current.ms = none := congrArg (fun parts => parts.2.2.2) selected
  have curBit : current.regs.get .r14 = BitVec.ofNat 64 (scalar.testBit i.val).toNat := by
    rw [regs, Regs.get_set_same]
  have prevBit : current.regs.get .r13 = BitVec.ofNat 64 previous.toNat := by
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide), oldAtLoad, old]
  obtain ⟨mask, bit, stack, mem, awake, pc⟩ := mask_from_bit current curLive (scalar.testBit i.val) previous
    curBit prevBit
  have curPc : current.rip = load.rip + 7 := congrArg (fun parts => parts.2.1) selected
  have curMem : current.mem = load.mem := congrArg (fun parts => parts.2.2.1) selected
  have curStack : current.regs.get .rsp = s.regs.get .rsp := by
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide), stackAtLoad]
  have run : execute swapMaskCode s = execute [xorPrevious, copyMask, negateMask] current := by
    simp only [swapMaskCode, execute, List.foldl_append]
    rfl
  dsimp only
  rw [run]
  refine ⟨mask, bit.trans curBit, stack.trans curStack, mem.trans (curMem.trans memAtLoad), awake, ?_⟩
  rw [pc, curPc, show load.rip = s.rip + 14 from pcAtLoad, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem swap_mask_keeps (s : Cpu) (live : s.ms = none) (scalar : Nat) (i : Fin 255)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (limb : s.readMem .q (limbAddress s i.val) = scalarLimb scalar (i.val / 64))
    (r : GPR) (fixed : r = .r12 ∨ r = .rbp) :
    (execute swapMaskCode s).regs.get r = s.regs.get r := by
  let load := execute (indexCode ++ wordCode) s
  let current := step maskBit (step shiftLimb load)
  obtain ⟨value, count, _, _, _, liveAtLoad, _⟩ := read_scalar_limb s live scalar i index limb
  have selected := selected_bit load liveAtLoad scalar i value count
  have regs : current.regs = load.regs.set .r14 (BitVec.ofNat 64 (scalar.testBit i.val).toNat) := congrArg Prod.fst selected
  have curLive : current.ms = none := congrArg (fun parts => parts.2.2.2) selected
  have next : current.regs.get r = s.regs.get r := by
    rw [regs]
    have different : .r14 ≠ r := by rcases fixed with rfl | rfl <;> decide
    exact (Regs.get_set_ne _ _ _ _ different).trans (scalar_setup_keeps s live r fixed)
  have opRun : execute swapMaskCode s = execute [xorPrevious, copyMask, negateMask] current := by
    simp only [swapMaskCode, execute, List.foldl_append]
    rfl
  rw [opRun]
  exact (mask_tail_keeps current curLive r fixed).trans next

end Crypto.X25519.Ladder.X86_64
