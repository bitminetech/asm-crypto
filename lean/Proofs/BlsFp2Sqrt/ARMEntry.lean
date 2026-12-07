import Proofs.BlsFp2Sqrt.ARMInvocation
import Proofs.BlsFp2Sqrt.ARMCode
import Proofs.BlsFpToBytes.ARMEntry

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside)

def captured (s : State) : State := runDecoded enter s

structure CapturePost (base : Address) (s current : State) : Prop where
  input : current.readReg64 .x20 = (inputArea s).base
  output : current.readReg64 .x19 = (outputArea s).base
  exponent : current.readReg64 .x23 = (exponentArea base).base
  sp : current.sp = (workArea s).base
  pc : current.pc = base + 44#64
  memory : current.mem = frameMem s 96#64
  live : current.status = s.status

abbrev Captured (base : Address) (s : State) := CapturePost base s (captured s)

theorem saved_base (s : State) : (savedArea s).base = s.sp - 96#64 := by
  change s.sp - 1328#64 + 1232#64 = s.sp - 96#64
  bv_omega

theorem saved_valid {base : Address} (c : Invocation base) : (savedArea c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by decide : 1232 + 96 ≤ 1328)

theorem saved_inside {base : Address} (c : Invocation base) (p : Address) :
    (savedArea c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by decide : 1232 + 96 ≤ 1328) p

theorem saved_write {base : Address} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← saved_base]
  exact caller_region_write _ _ (saved_valid c) (fun p inside => c.writeStack p (saved_inside c p inside))
    _ _ (by change _ ≤ 96; have := i.isLt; omega)

def installed (s : State) : State :=
  s.writeReg64 .x19 (s.readReg64 .x1)
    |>.writeReg64 .x20 (s.readReg64 .x0)
    |>.writeReg64 .x23 (s.pc + BitVec.ofInt 64 (arm64ExponentDelta - arm64ExponentSite) + 8#64)
    |>.setPC (s.pc + 12#64)

private theorem install_effect (s : State) : runDecoded setup s = installed s := by
  simp (config := {decide := true}) [installed, runDecoded, setup, move, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    BitVec.add_assoc]
  all_goals rfl

private theorem complete_capture {base : Address} (c : Invocation base) :
    captured c.cpu = installed (reserveLocals (enteredState c.cpu 96#64) 192) := by
  have sp := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (eq_of_beq c.alignedSP) (by decide)
  unfold captured enter
  rw [run_append, enter_caller _ _ c.alignedSP sp (saved_write c), install_effect]

def reservation (s : State) : State := reserveLocals (enteredState s 96#64) 192

private theorem reserved_pc (s : State) : (reservation s).pc = s.pc + 32#64 := by
  change s.pc + 28#64 + 4#64 = _
  rw [BitVec.add_assoc]
  rfl

private theorem reserved_sp (s : State) : (reservation s).sp = (workArea s).base := by
  change s.sp - 96#64 - 192#64 = _
  rw [BitVec.sub_sub]
  exact (work_base s).symm

private theorem installed_exponent (s : State) :
    (installed s).readReg64 .x23 =
      s.pc + (BitVec.ofInt 64 (arm64ExponentDelta - arm64ExponentSite) + 8#64) := by
  change s.pc + BitVec.ofInt 64 (arm64ExponentDelta - arm64ExponentSite) + 8#64 = _
  exact BitVec.add_assoc _ _ _

private theorem installed_pc (s : State) : (installed s).pc = s.pc + 12#64 := rfl

private theorem install_input (s : State) :
    (installed s).readReg64 .x20 = s.readReg64 .x0 := rfl
private theorem install_output (s : State) :
    (installed s).readReg64 .x19 = s.readReg64 .x1 := rfl
private theorem install_sp (s : State) : (installed s).sp = s.sp := rfl
private theorem install_mem (s : State) : (installed s).mem = s.mem := rfl
private theorem install_status (s : State) : (installed s).status = s.status := rfl
private theorem reserved_input (s : State) : (reservation s).readReg64 .x0 = (inputArea s).base := rfl
private theorem reserved_output (s : State) : (reservation s).readReg64 .x1 = (outputArea s).base := rfl
private theorem reserved_mem (s : State) : (reservation s).mem = frameMem s 96#64 := rfl
private theorem reserved_status (s : State) : (reservation s).status = s.status := rfl

private theorem install_exponent_area (base : Address) (s : State) (address : s.pc = base) :
    (installed (reservation s)).readReg64 .x23 = (exponentArea base).base := by
  have h := installed_exponent (reservation s)
  have before := reserved_pc s
  have displacement : (32#64 + (BitVec.ofInt 64 (arm64ExponentDelta - arm64ExponentSite) + 8#64)) =
      BitVec.ofInt 64 arm64ExponentDelta := by decide +kernel
  calc
    _ = (reservation s).pc + _ := h
    _ = s.pc + (32#64 + _) := by rw [before, BitVec.add_assoc]
    _ = (exponentArea base).base := congrArg₂ (· + ·) address displacement

private theorem install_address (base : Address) (s : State) (address : s.pc = base) :
    (installed (reservation s)).pc = base + 44#64 := by
  calc
    _ = (reservation s).pc + 12#64 := installed_pc _
    _ = s.pc + (32#64 + 12#64) := by rw [reserved_pc, BitVec.add_assoc]
    _ = base + 44#64 := congrArg (· + 44#64) address

private theorem post_installation (base : Address) (s : State) (address : s.pc = base) :
    CapturePost base s (installed (reservation s)) :=
  ⟨(install_input _).trans (reserved_input s), (install_output _).trans (reserved_output s),
    install_exponent_area base s address, (install_sp _).trans (reserved_sp s),
    install_address base s address, (install_mem _).trans (reserved_mem s),
    (install_status _).trans (reserved_status s)⟩

private theorem capture_post (base : Address) (s current : State) (address : s.pc = base)
    (installation : current = installed (reservation s)) : CapturePost base s current := by
  subst current
  exact post_installation base s address

theorem capture_effect {base : Address} (c : Invocation base) : Captured base c.cpu :=
  capture_post base c.cpu (captured c.cpu) c.pc (complete_capture c)

theorem captured_outside {base : Address} (c : Invocation base) (cap : Captured base c.cpu)
    (p : Address) (outside : ¬(savedArea c.cpu).Contains p) :
    (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (saved_valid c) p outside
  rw [saved_base] at delta
  rw [cap.memory]
  exact writeWords_outside _ _ _ 12 p delta

end Crypto.BlsFp2Sqrt.ARM64
