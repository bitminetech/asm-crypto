import Proofs.SHA512Block.ARM64SeedFrame

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

def seedCopyTest : List Arm64.Instr := [.cbz .W64 false .x10 20#64]
def seedCopyByte : List Arm64.Instr :=
  [.ldr .W32 .B8 false .x12 (.PostIndex .x20 1#64),
    .str .B8 .x12 (.PostIndex .x11 1#64),
    .addSubImm .W64 .SUB .x10 .x10 1#12 false, .b (-16#64)]

theorem seedCopy_decodes : checkStraightLine SeedRoutine.update.image 172 seedCopyTest = true ∧
    checkStraightLine SeedRoutine.update.image 176 seedCopyByte = true := by decide +kernel

structure CopyTestView (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  regs : out.regs = s.regs
  status : out.status = s.status
  pc : out.pc = s.pc + (if s.readReg64 .x10 = 0#64 then 20#64 else 4#64)

theorem seedCopyTest_effect (s : Arm64.State) : CopyTestView s (runDecoded seedCopyTest s) := by
  have reader : s.readReg .W64 .x10 = s.readReg64 .x10 := rfl
  by_cases done : s.readReg64 .x10 = 0#64 <;> constructor <;>
    simp [seedCopyTest, runDecoded, Arm64.execInstWithSvc, Arm64.State.advancePC,
      Arm64.State.setPC, reader, done]

structure SeedCopyByteView (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem.write8 (s.readReg64 .x11) (s.mem.read8 (s.readReg64 .x20))
  source : out.readReg64 .x20 = s.readReg64 .x20 + 1#64
  target : out.readReg64 .x11 = s.readReg64 .x11 + 1#64
  left : out.readReg64 .x10 = s.readReg64 .x10 - 1#64
  context : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc - 4#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedCopyByte_effect (s : Arm64.State)
    (read : s.mem.canRead (s.readReg64 .x20) 1 = true)
    (write : s.mem.canWrite (s.readReg64 .x11) 1 = true) :
    SeedCopyByteView s (runDecoded seedCopyByte s) := by
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at read write
  have subtract := addWithCarry64_sub (s.regs.regs 10#5) 1#64
  change (Arm64.AddWithCarry64 (s.regs.regs 10#5) 18446744073709551614#64 true).1 = _ at subtract
  constructor <;>
    simp (config := {decide := true}) [seedCopyByte, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
      Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, BitVec.truncate_eq_setWidth, BitVec.add_assoc, BitVec.sub_eq_add_neg,
      read, write, subtract]

end Crypto.SHA512Block.ARM64
