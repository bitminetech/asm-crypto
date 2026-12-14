import Proofs.KzgCellChallenge.Capacity
import Proofs.KzgCellChallenge.ARMHeader

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.CellChallenge.ARM64.Qualified

open Crypto.Kzg.CellChallenge.Profiles

inductive Profile where
  | linux | linuxSha | windows | windowsSha | macos | macosSha
  | linuxProbe | linuxShaProbe | windowsProbe | windowsShaProbe
  deriving DecidableEq

def Profile.probe : Profile → Linked
  | .linux => linux_arm64_probe
  | .linuxSha => linux_arm64_sha_probe
  | .windows => windows_arm64_probe
  | .windowsSha => windows_arm64_sha_probe
  | .macos => macos_arm64_probe
  | .macosSha => macos_arm64_sha_probe
  | .linuxProbe => linux_arm64_probe
  | .linuxShaProbe => linux_arm64_sha_probe
  | .windowsProbe => windows_arm64_probe
  | .windowsShaProbe => windows_arm64_sha_probe

def Profile.delivery : Profile → Linked
  | .linux => linux_arm64_runner
  | .linuxSha => linux_arm64_sha_runner
  | .windows => windows_arm64_runner
  | .windowsSha => windows_arm64_sha_runner
  | .macos => macos_arm64_probe
  | .macosSha => macos_arm64_sha_probe
  | .linuxProbe => linux_arm64_probe
  | .linuxShaProbe => linux_arm64_sha_probe
  | .windowsProbe => windows_arm64_probe
  | .windowsShaProbe => windows_arm64_sha_probe

open Arm64 (Instr State)
open Crypto.ARM64.Imported (runDecoded)

def checkOps : List Instr := [
  .ldr .W64 .X64 false .x9 (.Offset .x0 0),
  .ldr .W64 .X64 false .x10 (.Offset .x0 16),
  .moveWide .W64 .MOVZ .x11 48 0,
  .dataProc3 .W64 .MADD .x9 .x9 .x11 .xzr,
  .moveWide .W64 .MOVZ .x11 2112 0,
  .dataProc3 .W64 .MADD .x9 .x10 .x11 .x9,
  .addSubImm .W64 .ADD .x9 .x9 112 false,
  .ldr .W64 .X64 false .x10 (.Offset .x1 0),
  .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0,
  move .x9 .x0, move .x0 .x2, .addSubImm .W64 .ADD .x2 .x1 8 false, move .x1 .x9,
  .bCond .CS 12#64]

def shortOps : List Instr := [.moveWide .W64 .MOVZ .x0 1 0, .b 296#64]

def program (l : Linked) (base : BitVec 64) : Arm64.Program :=
  { Arm64.Program.ofSvc Arm64.noSyscalls with base, code := l.instructions.toList.map UInt8.toBitVec }

def guardDecode (l : Linked) :=
  (List.range 16).mapM fun i => ((program l 0#64).readWordOff (28 + 4 * i)).bind Arm64.decode

theorem guard_exact (p : Profile) : guardDecode p.delivery = some (checkOps ++ shortOps) := by
  cases p <;> decide +kernel

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add carry64_sub_ge)

def required (s : State) :=
  scratchWord (s.mem.read64 (s.readReg64 .x0)) (s.mem.read64 (s.readReg64 .x0 + 16#64))

structure Ready (s t : State) : Prop where
  pc : t.pc = (if (required s).toNat ≤ (s.mem.read64 (s.readReg64 .x1)).toNat
               then s.pc + 64#64 else s.pc + 56#64)
  result : t.readReg64 .x0 = s.readReg64 .x2
  request : t.readReg64 .x1 = s.readReg64 .x0
  work : t.readReg64 .x2 = s.readReg64 .x1 + 8#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

set_option maxHeartbeats 12000000 in
theorem guard_effect (s : State)
    (m : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (n : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (capacity : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    Ready s (runDecoded checkOps s) := by
  simp (config := {decide := true}) [State.readReg64, Reg.x0, Reg.x1, RegFile.read] at m n capacity
  constructor <;>
    simp (config := {decide := true}) [checkOps, move, required, scratchWord, runDecoded,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, execMoveWide, execAddSubShift,
      execDataProc3, execAddSubImm, evalAddSub, execLdr, evalAddrMode, ConditionHolds,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
      State.writeReg, State.readReg, State.readReg64, State.writeReg64, State.setPState,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
      Reg.x9, Reg.x10, Reg.x11, m, n, capacity, addWithCarry64_add, carry64_sub_ge, BitVec.add_assoc]
  all_goals
    by_cases ok : ((s.mem.read64 (s.regs.regs 0#5)).toNat * 48 +
        ((s.mem.read64 (s.regs.regs 0#5 + 16#64)).toNat * 2112 + 112)) % 18446744073709551616 ≤
        (s.mem.read64 (s.regs.regs 1#5)).toNat
    · rw [if_pos ok] <;> first | rfl | rw [if_pos ok]
    · rw [if_neg ok] <;> first | rfl | rw [if_neg ok]

end Crypto.Kzg.CellChallenge.ARM64.Qualified
