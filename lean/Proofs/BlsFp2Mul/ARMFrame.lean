import Proofs.BlsFp2Mul.ARMMemory
import Proofs.BlsFpMul.ARMStack

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64 addWithCarry64_add addWithCarry64_sub)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305 (Word)

def frameBytes : Nat := 384

def allocated (s : Arm64.State) : Word := s.sp - BitVec.ofNat 64 frameBytes

def savedAddress (s : Arm64.State) : Word := allocated s + 288#64

def savedValue (s : Arm64.State) (i : Nat) : Word := s.readReg64 (.gpr (BitVec.ofNat 5 (19+i)))

def enterFrame : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 384 false, stp .x19 .x20 .sp 288, stp .x21 .x22 .sp 304,
   stp .x23 .x24 .sp 320, stp .x25 .x26 .sp 336, stp .x27 .x28 .sp 352]

def exitFrame : List Arm64.Instr :=
  [ldp .x27 .x28 .sp 352, ldp .x25 .x26 .sp 336, ldp .x23 .x24 .sp 320, ldp .x21 .x22 .sp 304,
   ldp .x19 .x20 .sp 288, .addSubImm .W64 .ADD .sp .sp 384 false, .ret .lr]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
theorem exact_frame : window 0 6 = enterFrame ∧ window 1172 1179 = exitFrame := by
  decide +kernel

def entered (s : Arm64.State) : Arm64.State :=
  (s.setMem (writeWords s.mem (savedAddress s) (savedValue s) 10)).writeReg64 .sp (allocated s)
    |>.setPC (s.pc + 24#64)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem prologue (s : Arm64.State) (aligned : allocated s &&& 15#64 = 0#64)
    (grants : WriteWords s.mem (savedAddress s) 10) : runDecoded enterFrame s = entered s := by
  have h0 := grants 0 (by decide)
  have h1 := grants 1 (by decide)
  have h2 := grants 2 (by decide)
  have h3 := grants 3 (by decide)
  have h4 := grants 4 (by decide)
  have h5 := grants 5 (by decide)
  have h6 := grants 6 (by decide)
  have h7 := grants 7 (by decide)
  have h8 := grants 8 (by decide)
  have h9 := grants 9 (by decide)
  have base (p : Word) : p - 384#64 = p + 18446744073709551232#64 := BitVec.sub_eq_add_neg _ _
  have takeFrame (p : Word) : (Arm64.AddWithCarry64 p (18446744073709551231#64) true).1 = p - 384#64 :=
    addWithCarry64_sub p 384#64
  simp [savedAddress, allocated, frameBytes, base, BitVec.add_assoc] at aligned h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp (config := {decide := true}) [enterFrame, stp, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.State.spAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.writeReg,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setMem,
    Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc, takeFrame, base, entered, savedAddress,
    allocated, frameBytes, writeWords, savedValue, aligned, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28]

def restored (s : Arm64.State) : Arm64.State :=
  let restore (q : Arm64.State) (i : Nat) :=
    q.writeReg64 (.gpr (BitVec.ofNat 5 (19+i))) (s.mem.read64 (s.sp + BitVec.ofNat 64 (288+8*i)))
  let out := ([8,9,6,7,4,5,2,3,0,1] : List Nat).foldl restore s
  (out.writeReg64 .sp (s.sp + 384#64)).setPC (s.readReg64 .lr)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem epilogue (s : Arm64.State) (aligned : s.sp &&& 15#64 = 0#64)
    (grants : ReadWords s.mem (s.sp + 288#64) 10) : runDecoded exitFrame s = restored s := by
  have h0 := grants 0 (by decide)
  have h1 := grants 1 (by decide)
  have h2 := grants 2 (by decide)
  have h3 := grants 3 (by decide)
  have h4 := grants 4 (by decide)
  have h5 := grants 5 (by decide)
  have h6 := grants 6 (by decide)
  have h7 := grants 7 (by decide)
  have h8 := grants 8 (by decide)
  have h9 := grants 9 (by decide)
  simp [BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp (config := {decide := true}) [exitFrame, ldp, restored, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.State.spAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, addWithCarry64_add, aligned,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21,
    Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.lr]

end Crypto.BlsFp2Mul.ARM64
