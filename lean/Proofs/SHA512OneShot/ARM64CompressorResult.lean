import Proofs.SHA512OneShot.ARM64CompressorTrace
import Proofs.SHA512OneShot.ARM64BlockLoopFrame

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.Reference.SHA512Block (Word Block compress)
open Crypto.SHA512Block.ARM64

theorem compressor_keepsRegisters (s : Arm64.State) (n : Nat) :
    RegisterFrame nativeSaved s (runCompressor n s) := by
  exact ((decoded_register_frame nativeSaved blockGate s (by decide +kernel)).trans (runBlocks_keepsRegisters _ n)).trans
    (decoded_register_frame nativeSaved blockEpilogue _ (by decide +kernel))

theorem blockEpilogue_effect (s : Arm64.State) :
    runDecoded blockEpilogue s = { s with sp := s.sp + 640#64, pc := s.readReg64 .lr } := by
  simp (config := {decide := true}) [blockEpilogue, blockReturn, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, addWithCarry64_add]

structure CompressorResult (s out : Arm64.State) (blocks : List Block) : Prop where
  stack : out.sp = s.sp
  cursor : out.pc = s.readReg64 .lr
  registers : RegisterFrame nativeSaved s out
  hash : inputHash out = blocks.foldl (fun h block => compress block h) (inputHash s)
  outside : ∀ p, 640 ≤ (p - (s.sp - 640#64)).toNat → 64 ≤ (p - hashAddress s).toNat →
    out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
theorem runCompressor_result (blocks : List Block) (s : Arm64.State) (ready : LoopInputs blocks (prepared s))
    (count : s.readReg64 .x2 = BitVec.ofNat 64 blocks.length) :
    CompressorResult s (runCompressor blocks.length s) blocks := by
  let p := prepared s
  let e := compressorEnd blocks.length s
  have front := blockGate_effect s
  have num : p.readReg64 .x2 = BitVec.ofNat 64 blocks.length := by
    change p.regs.regs 2#5 = _
    rw [show p.regs = s.regs from front.registers]
    exact count
  have hashPtr : hashAddress p = hashAddress s := by
    change p.regs.regs 0#5 = s.regs.regs 0#5
    rw [show p.regs = s.regs from front.registers]
  have frame := runBlocks_frame blocks p ready num
  have digest := runBlocks_hash blocks p ready num
  have before : inputHash p = inputHash s := by
    simp only [inputHash, digestWord, hashPtr, show p.mem = s.mem from front.memory]
  have exited := blockEpilogue_effect e
  have stack : e.sp = s.sp - 640#64 := frame.stack.trans front.stack
  have keeps := compressor_keepsRegisters s blocks.length
  refine ⟨?_, ?_, keeps, ?_, ?_⟩
  · change (runDecoded blockEpilogue e).sp = _
    rw [exited]
    change e.sp + 640#64 = s.sp
    rw [stack, BitVec.sub_add_cancel]
  · change (runDecoded blockEpilogue e).pc = _
    rw [exited]
    have link := keeps.regs 30 (by decide)
    change (runDecoded blockEpilogue e).regs.regs 30#5 = s.regs.regs 30#5 at link
    rw [exited] at link
    exact link
  · change inputHash (runDecoded blockEpilogue e) = _
    rw [exited]
    change inputHash e = _
    exact digest.trans (congrArg (fun initial => blocks.foldl (fun h block => compress block h) initial) before)
  · intro pos away distinct
    change (runDecoded blockEpilogue e).mem.cells pos = _
    rw [exited]
    change e.mem.cells pos = _
    exact (frame.outside pos (by rw [show p.sp = _ from front.stack]; exact away)
      (by rw [hashPtr]; exact distinct)).trans (congrArg (fun m => m.cells pos) front.memory)

set_option maxRecDepth 8192 in
theorem compressor_context (blocks : List Block) (s : Arm64.State) (ready : LoopInputs blocks (prepared s))
    (count : s.readReg64 .x2 = BitVec.ofNat 64 blocks.length) :
    hashAddress (runCompressor blocks.length s) = hashAddress s := by
  let p := prepared s
  have front := blockGate_effect s
  have n : p.readReg64 .x2 = BitVec.ofNat 64 blocks.length := by
    change p.regs.regs 2#5 = _
    rw [show p.regs = s.regs from front.registers]
    exact count
  have address : hashAddress p = hashAddress s := by
    change p.regs.regs 0#5 = s.regs.regs 0#5
    rw [show p.regs = s.regs from front.registers]
  have frame := runBlocks_frame blocks p ready n
  unfold runCompressor
  rw [blockEpilogue_effect]
  change hashAddress (runBlocks blocks.length p) = hashAddress s
  exact frame.hash.trans address

end Crypto.SHA512OneShot.ARM64
