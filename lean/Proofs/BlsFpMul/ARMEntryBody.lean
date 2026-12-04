import Proofs.BlsFpMul.ARMProducts
import Proofs.BlsFpMul.ARMCorrections
import Proofs.ModularAdd.ARMMemory

namespace Crypto.BlsFpMul.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul.ARM64 (clear)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)


def readWords (m : Arm64.Memory) (base : Word) : List Word :=
  [m.read64 base, m.read64 (base + 8#64), m.read64 (base + 16#64), m.read64 (base + 24#64),
   m.read64 (base + 32#64), m.read64 (base + 40#64)]

structure EntryFrame (before after : Arm64.State) : Prop where
  input : multiplicand after = readWords before.mem (before.readReg64 .x1)
  zero : lowAccumulator after = [0, 0, 0, 0, 0, 0, 0]
  table : after.readReg64 .x20 = before.pc + BitVec.ofNat 64 (arm64ModulusOffset - 12)
  destination : after.readReg64 .x0 = before.readReg64 .x0
  right : after.readReg64 .x2 = before.readReg64 .x2
  memory : after.mem = before.mem
  stack : after.sp = before.sp
  status : after.status = before.status
  link : after.readReg64 .lr = before.readReg64 .lr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem entry_effect (s : Arm64.State) (left : TableReads s.mem (s.readReg64 .x1)) :
    EntryFrame s (runDecoded entryBody s) := by
  have h0 := left.first
  have h1 := left.second
  have h2 := left.third
  have h3 := left.fourth
  have h4 := left.fifth
  have h5 := left.sixth
  simp only [Arm64.Reg.x1] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [entryBody, clear, runDecoded, readWords, multiplicand, lowAccumulator,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execMoveWide, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
      Arm64.State.writeReg, trace_read_write_reg64, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x20, Arm64.Reg.lr, BitVec.add_assoc,
      h0, h1, h2, h3, h4, h5, arm64ModulusOffset]

end Crypto.BlsFpMul.ARM64
