import Proofs.HKDFSHA256.ARM64ExpandCode
import Proofs.HKDFSHA256.ExpandContract
import Proofs.HMACSHA256.ARM64Concurrency

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference
open Crypto.HMACSHA256.ARM64 (Addr decodeRange finish key routineAddress runRange)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

def keyArguments (base : Addr) (s : Arm64.State) : Arm64.State :=
  let args := (s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 (s.sp + 96#64)
  (args.writeReg64 .lr (routineAddress base expand + 0x7c#64)).setPC (routineAddress base key)

def finishArguments (base : Addr) (s : Arm64.State) : Arm64.State :=
  let args := (s.writeReg64 .x0 (s.readReg64 .x21 + 8#64)).writeReg64 .x1 (s.sp + 96#64)
  let args := args.writeReg64 .x2 (s.sp + 160#64)
  (args.writeReg64 .lr (routineAddress base expand + 0x190#64)).setPC (routineAddress base finish)

theorem expand_key_arguments (base : Addr) (s : Arm64.State)
    (pc : s.pc = routineAddress base expand + 0x70#64) :
    runRange expand 0x70 3 s = some (keyArguments base s) := by
  have decoded : decodeRange expand 0x70 3 = some [
      .logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0,
      .addSubImm .W64 .ADD .x1 .sp 96#12 false,
      .bl 392#64] := by decide +kernel
  have target : BitVec.ofInt 64 expand.offset + 0x200#64 = BitVec.ofInt 64 key.offset := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  simp (config := {decide := true}) [keyArguments, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.execAddSubImm, Arm64.evalLogical, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.RegFile.write, Arm64.RegFile.read, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19,
    Arm64.Reg.lr, BitVec.add_assoc, addWithCarry64_add, pc, routineAddress, target]

theorem expand_finish_arguments (base : Addr) (s : Arm64.State)
    (pc : s.pc = routineAddress base expand + 0x180#64) :
    runRange expand 0x180 4 s = some (finishArguments base s) := by
  have decoded : decodeRange expand 0x180 4 = some [
      .addSubImm .W64 .ADD .x0 .x21 8#12 false,
      .addSubImm .W64 .ADD .x1 .sp 96#12 false,
      .addSubImm .W64 .ADD .x2 .sp 160#12 false,
      .bl 260#64] := by decide +kernel
  have target : BitVec.ofInt 64 expand.offset + 0x290#64 = BitVec.ofInt 64 finish.offset := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  simp (config := {decide := true}) [finishArguments, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.RegFile.write, Arm64.RegFile.read, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x21, Arm64.Reg.lr, BitVec.add_assoc, addWithCarry64_add, pc, routineAddress, target]

def infoCopyArguments (s : Arm64.State) : Arm64.State :=
  let info := s.readReg64 .x20
  let args := (s.writeReg64 .x8 (s.readReg64 .x21 + 128#64)).writeReg64 .x6
    (info + s.mem.read64 (info + 8#64))
  (args.writeReg64 .x7 (s.readReg64 .x25)).setPC (s.pc + 16#64)

theorem expand_info_copy_arguments (s : Arm64.State)
    (read : s.mem.canRead (s.readReg64 .x20 + 8#64) 8 = true) :
    runRange expand 0x7c 4 s = some (infoCopyArguments s) := by
  have decoded : decodeRange expand 0x7c 4 = some [
    .addSubImm .W64 .ADD .x8 .x21 128#12 false,
    .ldr .W64 .X64 false .x6 (.Offset .x20 8#64),
    .addSubShift .W64 .ADD .x6 .x20 .x6 .LSL 0,
    .logicalShift .W64 .ORR .x7 .xzr .x25 .LSL 0] := by decide +kernel
  rw [runRange, decoded, Option.map_some, Option.some.injEq]
  change s.mem.canRead (s.regs.regs 20#5 + 8#64) 8 = true at read
  simp (config := {decide := true}) [infoCopyArguments, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.execAddSubImm, Arm64.execAddSubShift, Arm64.execLogicalShift,
    Arm64.evalAddSub, Arm64.evalLogical, Arm64.evalAddrMode, Arm64.shiftVal, Arm64.shift64,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPC,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.RegFile.write,
    Arm64.RegFile.read, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x20, Arm64.Reg.x21,
    Arm64.Reg.x25, addWithCarry64_add, BitVec.add_assoc, read]
  funext i
  by_cases d : i = 6#5 <;> by_cases n : i = 7#5 <;> simp [d, n]

end Crypto.HKDFSHA256.ARM64
