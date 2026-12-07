import Proofs.SHA512Blocks.ARM64UpdatePath

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512OneShot.ARM64 (fullCall)
open Crypto.SHA512Blocks.ARM64 (Subcall returned)

structure TailRegisters (a b : Arm64.State) (advance : Word) : Prop where
  context : b.readReg64 .x19 = a.readReg64 .x19
  source : b.readReg64 .x20 = a.readReg64 .x20 + advance
  length : b.readReg64 .x21 = a.readReg64 .x21

set_option maxRecDepth 8192 in
private theorem buffersView (s : Arm64.State) :
    TailRegisters s (runDecoded (fullCall.take 3) s) (s.readReg64 .x2 <<< 7) := by
  constructor <;>
    simp (config := {decide := true}) [fullCall, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.execAddSubShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical,
      Arm64.evalAddSub, Arm64.checkRegSPAligned, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add]

private theorem countRegs (s : Arm64.State) :
    TailRegisters s (runDecoded ([storeCount, pointCount] ++ [fullBranch]) s) 0#64 := by
  by_cases aligned : s.spAligned = false <;>
    by_cases writable : s.mem.canWrite (s.sp + 96#64) 8 = false <;>
    constructor <;>
    simp (config := {decide := true}) [storeCount, pointCount, fullBranch, runDecoded, Arm64.execInstWithSvc,
      Arm64.execStr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem, Arm64.State.setStatus,
      Arm64.RegFile.read, Arm64.RegFile.write, aligned, writable]

theorem fullEntry_tailRegisters (s : Arm64.State) :
    TailRegisters s (fullEntry s) (s.readReg64 .x2 <<< 7) := by
  let buffers := runDecoded (fullCall.take 3) s
  have first := buffersView s
  have next := countRegs buffers
  have shape : fullEntry s = runDecoded ([storeCount, pointCount] ++ [fullBranch]) buffers := rfl
  rw [shape]
  exact ⟨next.context.trans first.context, (next.source.trans (BitVec.add_zero _)).trans first.source,
    next.length.trans first.length⟩

theorem compressionTailRegisters (s : Arm64.State) (call : Subcall (fullEntry s) (s.readReg64 .x2)) :
    TailRegisters s (returned (fullEntry s) (s.readReg64 .x2).toNat) (s.readReg64 .x2 <<< 7) := by
  have entry := fullEntry_tailRegisters s
  have regs := call.result.registers
  exact ⟨(regs.regs 19 (by decide)).trans entry.context, (regs.regs 20 (by decide)).trans entry.source,
    (regs.regs 21 (by decide)).trans entry.length⟩

end Crypto.SHA512Blocks.ARM64.Caller
