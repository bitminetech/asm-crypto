import Proofs.BlsPsi.ARMHeadLinked
import Proofs.BlsPsi.ARMScan
import Proofs.BlsPsi2.ARMZero

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead frameMem)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsPsi2.ARM64 (gatherMany gathered scan_value zeroInput scanEvents PlatformFrame keepX18)

theorem mask_linked {base : Address} {s : State} (pc : s.pc = base+120#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (maskEvents s.pc s.sp) (runDecoded finiteMask s) := by
  have checkedMask : checked 120 finiteMask = true := by decide +kernel
  obtain ⟨events,run⟩ := fragment_replay checkedMask pc loaded ((mask_effect s).active.trans live)
  rw [run.decoded_events, mask_events] at run
  exact replay_linked (routine := Image.wrapper) run (checkStraightLine_permitted checkedMask)

def maskedState (s : State) : State := runDecoded finiteMask (gatherMany (captured s) 6)

structure MaskedHead (c : State) : Prop where
  pc : (maskedState c).pc = c.pc+128#64
  stack : (maskedState c).sp = c.sp-384#64
  memory : (maskedState c).mem = frameMem c 96#64
  live : (maskedState c).status = c.status
  point : (maskedState c).readReg64 .x20 = c.readReg64 .x0
  result : (maskedState c).readReg64 .x19 = c.readReg64 .x1
  platform : PlatformFrame c (maskedState c)
  mask : (maskedState c).readReg64 .x22 =
    Crypto.BlsPsi2.finiteMask (zeroInput (captured c).mem (c.readReg64 .x0+192#64) != 0)

theorem masked_head {base : Address} (c : Invocation base) : MaskedHead c.cpu := by
  let first := captured c.cpu
  let scan := gatherMany first 6
  have h := capture_invocation c
  have g := gathered first 6
  have m := mask_effect scan
  refine ⟨?_,m.stack.trans (g.sp.trans h.sp),m.memory.trans (g.mem.trans h.memory),
    m.active.trans (g.active.trans h.active),?_,?_,?_,?_⟩
  · change (runDecoded finiteMask scan).pc = _
    rw [m.pc,g.pc,h.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · change (runDecoded finiteMask scan).readReg64 .x20 = _
    rw [m.keeps _ (by decide),g.keeps _ (by decide) (by decide) (by decide) (by decide),h.input]
  · change (runDecoded finiteMask scan).readReg64 .x19 = _
    rw [m.keeps _ (by decide),g.keeps _ (by decide) (by decide) (by decide) (by decide),h.output]
  · exact h.platform.trans (g.platform.trans (Crypto.AES128CTR.ARM64.decoded_register_frame keepX18
      finiteMask scan (by decide +kernel)))
  · change (runDecoded finiteMask scan).readReg64 .x22 = _
    rw [m.mask,g.accumulator,scan_value first h.zero,h.source]

def headMaskEvents (pc sp point : Address) : List InstructionObservation :=
  headEvents pc sp ++ (scanEvents (pc+48#64) (sp-384#64) (point+192#64) 6 ++
    maskEvents (pc+120#64) (sp-384#64))

theorem masked_head_linked {base : Address} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (headMaskEvents c.cpu.pc c.cpu.sp (c.cpu.readReg64 .x0))
      (maskedState c.cpu) := by
  let first := captured c.cpu
  let scan := gatherMany first 6
  have h := capture_invocation c
  have g := gathered first 6
  have head := head_linked c
  have rights (off : Nat) (fits : off+8 ≤ 288) :
      first.mem.canRead (c.cpu.readReg64 .x0+BitVec.ofNat 64 off) 8 = true := by
    change (captured c.cpu).mem.canRead _ _ = _
    rw [h.memory]
    exact writeWords_canRead _ _ _ _ _ _ (caller_region_read _ (pointArea c.cpu) c.pointValid c.readPoint off 8 fits)
  have grants (i : Fin 6) :
      first.mem.canRead (first.readReg64 .x12+BitVec.ofNat 64 (16 * i.val)) 8 = true ∧
      first.mem.canRead (first.readReg64 .x12+BitVec.ofNat 64 (16 * i.val)+8#64) 8 = true := by
    change (captured c.cpu).mem.canRead ((captured c.cpu).readReg64 .x12+_) 8 = true ∧
      (captured c.cpu).mem.canRead ((captured c.cpu).readReg64 .x12+_+8#64) 8 = true
    rw [h.source]
    constructor
    · simpa only [BitVec.ofNat_add,BitVec.add_assoc] using rights (192+16 * i.val) (by have := i.isLt; omega)
    · simpa only [BitVec.ofNat_add,BitVec.add_assoc] using rights (192+16 * i.val+8) (by have := i.isLt; omega)
  have site : first.pc = base+48#64 := h.pc.trans (congrArg (·+48#64) c.pc)
  have gatherRun := scan_linked site (head.keeps_code (c.loaded .wrapper)) (h.active.trans c.live)
    grants 6 (by decide)
  have atMask : scan.pc = base+120#64 := by
    rw [g.pc,h.pc,c.pc,BitVec.add_assoc]
    rfl
  have maskRun := mask_linked atMask (gatherRun.keeps_code (head.keeps_code (c.loaded .wrapper)))
    (g.active.trans (h.active.trans c.live))
  have publicPC : scan.pc = c.cpu.pc+120#64 := by rw [atMask,c.pc]
  rw [publicPC,g.sp,h.sp] at maskRun
  rw [h.pc,h.sp,h.source] at gatherRun
  exact head.append (gatherRun.append maskRun)

end Crypto.BlsPsi.ARM64
