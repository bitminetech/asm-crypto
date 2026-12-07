import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMSelectTrace
import Proofs.BlsPsi2.ARMInvocation
import Proofs.BlsFp2Add.ARMEffects

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_word writeWords_outside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)

def selectStart (second : Bool) : Nat := if second then 220 else 152
def selectIndex (second : Bool) : Fin 3 := if second then 1 else 0

def selectSetup (second : Bool) : List Instr :=
  [if second then .addSubImm .W64 .ADD .x13 .x19 96 false else move .x13 .x19,
    .addSubImm .W64 .ADD .x14 .x19 192 false,
    .moveWide .W64 .MOVZ .x15 6 0]

theorem select_setup_checked (second : Bool) :
    checkStraightLine (routineImage arm64Instructions) (selectStart second) (selectSetup second) = true := by
  cases second <;> decide +kernel

def selectReady (second : Bool) (s : State) : State := runDecoded (selectSetup second) s

structure SelectSetup (second : Bool) (s t : State) : Prop where
  dst : t.readReg64 .x13 = (coordinateArea (s.readReg64 .x19) (selectIndex second)).base
  src : t.readReg64 .x14 = (temporary (s.readReg64 .x19)).base
  point : t.readReg64 .x19 = s.readReg64 .x19
  mask : t.readReg64 .x20 = s.readReg64 .x20
  count : t.readReg64 .x15 = 6#64
  sp : t.sp = s.sp
  active : t.status = s.status
  pc : t.pc = s.pc+12#64
  memory : t.mem = s.mem
  platform : PlatformFrame s t

set_option maxRecDepth 18000 in
theorem select_setup_effect (second : Bool) (s : State) :
    SelectSetup second s (selectReady second s) := by
  have platform : PlatformFrame s (selectReady second s) := by
    apply Crypto.AES128CTR.ARM64.decoded_register_frame
    cases second <;> decide +kernel
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,platform⟩
  all_goals
    cases second <;> simp (config := {decide := true}) [selectReady,selectSetup,selectIndex,coordinateArea,
      temporary,Crypto.HMACSHA256.regionSlice,stateArea,move,runDecoded,execInstWithSvc,
      execLogicalShift,evalLogical,shiftVal,shift64,execAddSubImm,evalAddSub,addWithCarry64_add,
      execMoveWide,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
      RegFile.read,RegFile.write,Reg.x13,Reg.x14,Reg.x15,Reg.x19,Reg.x20,BitVec.add_assoc]

def selectSetupEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩,⟨pc+8#64,pc+12#64,sp,sp,[]⟩]

theorem select_setup_events (second : Bool) (s : State) :
    decodedEvents (selectSetup second) s = selectSetupEvents s.pc s.sp := by
  cases second <;> simp (config := {decide := true}) [selectSetup,selectSetupEvents,decodedEvents,
    instructionObservation,dataAccesses,move,execInstWithSvc,execAddSubImm,evalAddSub,execMoveWide,
    execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,BitVec.add_assoc]

set_option maxRecDepth 18000 in
theorem select_setup_linked {base : Address} {s : State} (second : Bool)
    (pc : s.pc = base+BitVec.ofNat 64 (selectStart second)) (code : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (selectSetupEvents s.pc s.sp) (selectReady second s) := by
  obtain ⟨events,path⟩ := fragment_replay (select_setup_checked second) pc code
    ((select_setup_effect second s).active.trans live)
  rw [← select_setup_events,← path.decoded_events]
  exact @replay_linked Image (imageAt base) Image.wrapper s (selectReady second s) (selectSetup second)
    events path (checkStraightLine_permitted (select_setup_checked second))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem select_ready_rights {base : Address} {s : State} (c : Invocation base)
    (second : Bool) (point : s.readReg64 .x19 = c.cpu.readReg64 .x0)
    (rd : ∀ p, (pointArea c.cpu).Contains p → s.mem.canRead p 1 = true)
    (wr : ∀ p, (pointArea c.cpu).Contains p → s.mem.canWrite p 1 = true) :
    RegionPermits (selectReady second s) := by
  let t := selectReady second s
  let pos := (pointArea c.cpu).base
  have effect := select_setup_effect second s
  have dst : copiedRegion (t.readReg64 .x13) 12 = coordinateArea pos (selectIndex second) := by
    change (⟨t.readReg64 .x13,96⟩ : Region) = _
    rw [effect.dst,point]; rfl
  have src : copiedRegion (t.readReg64 .x14) 12 = temporary pos := by
    change (⟨t.readReg64 .x14,96⟩ : Region) = _
    rw [effect.src,point]; rfl
  have day := coordinate_valid c.pointValid (selectIndex second)
  have endValid := coordinate_valid c.pointValid 2
  have fit (i : Nat) (hi : i < 12) : 8 * i+8 ≤ 96 := by omega
  have oldValid : (copiedRegion (t.readReg64 .x13) 12).Valid := by rw [dst]; exact day
  have newValid : (copiedRegion (t.readReg64 .x14) 12).Valid := by rw [src]; exact endValid
  have oldHeld {p : Address} (h : (copiedRegion (t.readReg64 .x13) 12).Contains p) : (pointArea c.cpu).Contains p := by
    rw [dst] at h
    exact coordinate_inside c.pointValid _ p h
  have newHeld {p : Address} (h : (copiedRegion (t.readReg64 .x14) 12).Contains p) : (pointArea c.cpu).Contains p := by
    rw [src] at h
    exact coordinate_inside c.pointValid 2 p h
  refine ⟨oldValid,newValid,?_,?_,?_,?_⟩
  · rw [dst,src]
    exact coordinate_disjoint c.pointValid (by cases second <;> decide : selectIndex second ≠ 2)
  · intro j within
    rw [effect.memory]
    exact caller_region_read _ _ oldValid (fun p h => rd p (oldHeld h)) _ _ (fit j within)
  · intro j within
    rw [effect.memory]
    exact caller_region_read _ _ newValid (fun p h => rd p (newHeld h)) _ _ (fit j within)
  · intro j within
    rw [effect.memory]
    exact caller_region_write _ _ oldValid (fun p h => wr p (oldHeld h)) _ _ (fit j within)

theorem selected_coordinate {s t : State} {finite : Bool} (known : SelectedMany s t finite 6)
    (rights : RegionPermits s) :
    readFp2 t.mem (s.readReg64 .x13) =
      readFp2 s.mem (if finite then s.readReg64 .x14 else s.readReg64 .x13) := by
  let point := s.readReg64 .x13
  let source := if finite then s.readReg64 .x14 else point
  have captured (i : Nat) (fit : i < 12) :
      t.mem.read64 (point+BitVec.ofNat 64 (8 * i)) = s.mem.read64 (source+BitVec.ofNat 64 (8 * i)) := by
    rw [known.mem]
    exact writeWords_word _ _ _ _ _ fit (by decide)
  have lane (high : Bool) : readWords t.mem (point+(if high then 48#64 else 0#64)) =
      readWords s.mem (source+(if high then 48#64 else 0#64)) := by
    apply words_from_read
    intro i
    have same := captured ((if high then 6 else 0) + i.val) (by have := i.isLt; split <;> omega)
    have read (base : Address) : BlsFpNeg.ARM64.nthWord (readWords s.mem base) i.val =
        s.mem.read64 (base+BitVec.ofNat 64 (8 * i.val)) := by
      fin_cases i <;> simp [BlsFpNeg.ARM64.nthWord,readWords,BitVec.add_zero]
    rw [read]
    cases high <;> simpa [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc] using same
  have first := lane false
  have last := lane true
  simp only [Bool.false_eq_true,if_false,BitVec.add_zero] at first
  simp only [if_true] at last
  change BlsFp2Add.Coefficients.mk _ _ = BlsFp2Add.Coefficients.mk _ _
  rw [first,last]

end Crypto.BlsPsi2.ARM64
