import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMHead
import Proofs.BlsFp2SignBit.Arithmetic

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead frameMem)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp6MulV (representative)

def zeroInput (m : Arm64.Memory) (z : Address) : BitVec 64 :=
  (readWords m z).orReduce ||| (readWords m (z+48#64)).orReduce

theorem zero_input (m : Arm64.Memory) (point : Address) :
    zeroInput m (point+192#64) = 0#64 ↔ atInfinity (Crypto.BlsPsi2.readPoint m point) = true := by
  unfold atInfinity
  rw [beq_iff_eq]
  change _ ↔ representative ((readFp2 m (point+192#64)).bytes) = (0,0)
  rw [zeroInput,BitVec.or_eq_zero_iff]
  let low := readWords m (point+192#64)
  let high := readWords m (point+192#64+48#64)
  change (low.orReduce = 0 ∧ high.orReduce = 0) ↔
    (EthLib.Base.ByteOrder.ofLE low.bytes, EthLib.Base.ByteOrder.ofLE high.bytes) = (0,0)
  rw [Crypto.BlsFp2SignBit.zero_reduce, Crypto.BlsFp2SignBit.zero_reduce,Prod.ext_iff]

theorem scan_value (s : State) (clear : s.readReg64 .x9 = 0) :
    scanned s 6 = zeroInput s.mem (s.readReg64 .x12) := by
  simp only [scanned,zeroInput,readWords,Words.orReduce,clear,BitVec.zero_or,BitVec.add_assoc,BitVec.or_assoc]
  rw [show (0 : BitVec 64) = 0#64 from rfl,BitVec.zero_or]
  rw [show BitVec.ofNat 64 (16*0) = 0#64 from rfl,BitVec.add_zero]
  rfl

def maskedState (s : State) : State := runDecoded setMask (gatherMany (headState s) 6)

structure MaskedHead (c : State) : Prop where
  pc : (maskedState c).pc = c.pc+124#64
  stack : (maskedState c).sp = c.sp-288#64
  memory : (maskedState c).mem = frameMem c 96#64
  live : (maskedState c).status = c.status
  point : (maskedState c).readReg64 .x19 = c.readReg64 .x0
  platform : PlatformFrame c (maskedState c)
  mask : (maskedState c).readReg64 .x20 =
    finiteMask (zeroInput (headState c).mem (c.readReg64 .x0+192#64) != 0)

theorem masked_head {base : Address} (c : Invocation base) : MaskedHead c.cpu := by
  let first := headState c.cpu
  let scan := gatherMany first 6
  have h := head_effect c
  have g := gathered first 6
  have m := mask_effect scan
  refine ⟨?_,m.stack.trans (g.sp.trans h.sp),m.memory.trans (g.mem.trans h.memory),
    m.active.trans (g.active.trans h.active),?_,?_,?_⟩
  · change (runDecoded setMask scan).pc = _
    rw [m.pc,g.pc,h.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · change (runDecoded setMask scan).readReg64 .x19 = _
    rw [m.keeps _ (by decide),g.keeps _ (by decide) (by decide) (by decide) (by decide),h.input]
  · exact h.platform.trans (g.platform.trans (Crypto.AES128CTR.ARM64.decoded_register_frame keepX18
      setMask scan (by decide +kernel)))
  · change (runDecoded setMask scan).readReg64 .x20 = _
    rw [m.mask,g.accumulator,scan_value first h.zero,h.source]

def headMaskEvents (pc sp point : Address) : List InstructionObservation :=
  headEvents pc sp ++ (scanEvents (pc+44#64) (sp-288#64) (point+192#64) 6 ++
    maskEvents (pc+116#64) (sp-288#64))

theorem masked_head_linked {base : Address} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (headMaskEvents c.cpu.pc c.cpu.sp (c.cpu.readReg64 .x0))
      (maskedState c.cpu) := by
  let first := headState c.cpu
  let scan := gatherMany first 6
  have h := head_effect c
  have g := gathered first 6
  have head := head_linked c
  have rights (off : Nat) (fits : off+8 ≤ 288) :
      first.mem.canRead (c.cpu.readReg64 .x0+BitVec.ofNat 64 off) 8 = true := by
    change (headState c.cpu).mem.canRead _ _ = _
    rw [h.memory]
    exact writeWords_canRead _ _ _ _ _ _ (caller_region_read _ (pointArea c.cpu) c.pointValid c.readPoint off 8 fits)
  have grants (i : Fin 6) :
      first.mem.canRead (first.readReg64 .x12+BitVec.ofNat 64 (16 * i.val)) 8 = true ∧
      first.mem.canRead (first.readReg64 .x12+BitVec.ofNat 64 (16 * i.val)+8#64) 8 = true := by
    change (headState c.cpu).mem.canRead ((headState c.cpu).readReg64 .x12+_) 8 = true ∧
      (headState c.cpu).mem.canRead ((headState c.cpu).readReg64 .x12+_+8#64) 8 = true
    rw [h.source]
    constructor
    · simpa only [BitVec.ofNat_add,BitVec.add_assoc] using rights (192+16 * i.val) (by have := i.isLt; omega)
    · simpa only [BitVec.ofNat_add,BitVec.add_assoc] using rights (192+16 * i.val+8) (by have := i.isLt; omega)
  have site : first.pc = base+44#64 := h.pc.trans (congrArg (·+44#64) c.pc)
  have gatherRun := scan_linked site (head.keeps_code (c.loaded .wrapper)) (h.active.trans c.live)
    grants 6 (by decide)
  have atMask : scan.pc = base+116#64 := by
    rw [g.pc,h.pc,c.pc,BitVec.add_assoc]
    rfl
  have maskRun := mask_linked atMask (gatherRun.keeps_code (head.keeps_code (c.loaded .wrapper)))
    (g.active.trans (h.active.trans c.live))
  have publicPC : scan.pc = c.cpu.pc+116#64 := by rw [atMask,c.pc]
  rw [publicPC,g.sp,h.sp] at maskRun
  rw [h.pc,h.sp,h.source] at gatherRun
  exact head.append (gatherRun.append maskRun)

end Crypto.BlsPsi2.ARM64
