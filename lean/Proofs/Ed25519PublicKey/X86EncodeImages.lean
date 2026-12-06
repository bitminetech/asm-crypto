import Proofs.Ed25519PublicKey.X86PointControlReplay
import Proofs.X25519Invert.X86Latch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.SHA512Block.X86_64 (seedCall)
open Crypto.X86_64.FieldReplay (decodeAt)

def encodeImage := Ed25519PublicKeyImage.X86_64.point_encode
def powerImage := Ed25519PublicKeyImage.X86_64.fe_pow
def encodeSave := callerEnter 104#64 4
def encodeRestore := returnCode 104#64 4
def powerSave := callerEnter 72#64 4
def powerRestore := returnCode 72#64 4

def encoderMov (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

def encoderLea (dst base : GPR) (off len : Nat) : Instr :=
  ⟨.lea .q dst {base := some base, disp := BitVec.ofNat 64 off}, len⟩

def encodePowerArgs : List Instr :=
  [encoderMov .rbx .rdi, encoderMov .rbp .rsi, encoderLea .rdi .rbp 64 4,
    ⟨.lea .q .rsi {ripRel := true, disp := 2337#64}, 7⟩, encoderMov .rdx .rsp]
def encodeXArgs : List Instr := [encoderLea .rdi .rsp 32 5, encoderMov .rsi .rbp, encoderMov .rdx .rsp]
def encodeYArgs : List Instr := [encoderLea .rdi .rsp 64 5, encoderLea .rsi .rbp 32 4, encoderMov .rdx .rsp]
def encodeFreezeArgs (off : Nat) : List Instr := [encoderLea .rdi .rsp off 5, encoderLea .rsi .rsp off 5]

private def loadLocal (dst : GPR) (off : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := BitVec.ofNat 64 off}), 5⟩
private def storeOutput (src : GPR) (off : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rbx, disp := BitVec.ofNat 64 off}) (.reg src), if off = 0 then 3 else 4⟩

def encodeFinishCode : List Instr :=
  [loadLocal .rcx 32, ⟨.shift .shl .q (.reg .rcx) (.imm8 63#8), 4⟩,
    loadLocal .rax 88, ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩, storeOutput .rax 24] ++
  (List.range 3).flatMap (fun i => [loadLocal .rax (64+8*i), storeOutput .rax (8*i)])

def powerSetup : List Instr :=
  [encoderMov .rbx .rdx, encoderMov .r13 .rsi] ++
  (List.range 4).flatMap (fun i => snapshotWord .rdi (8*i) (8*i)) ++
  (List.range 4).map (fun i => ⟨.mov .q
    (.mem {base := some .rsp, disp := BitVec.ofNat 64 (32+8*i)})
    (.imm (if i = 0 then 1#64 else 0#64)), 9⟩) ++
  [⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩]

def powerSquareArgs : List Instr := [encoderLea .rdi .rsp 32 5, encoderLea .rsi .rsp 32 5, encoderLea .rdx .rsp 32 5]
def powerProductArgs : List Instr := [encoderLea .rdi .rsp 32 5, encoderLea .rsi .rsp 32 5, encoderMov .rdx .rsp]

def powerProbeLoad : List Instr :=
  [encoderMov .rax .r12, ⟨.shift .shr .q (.reg .rax) (.imm8 6#8), 4⟩,
    ⟨.mov .q (.reg .rax) (.mem {base := some .r13, index := some .rax, scale := .s8}), 5⟩,
    ⟨.mov .d (.reg .rcx) (.reg .r12), 3⟩]
def powerShift : Instr := ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
def powerProbeTest : List Instr :=
  [⟨.bin .test .b (.reg .rax) (.imm 1#64), 2⟩, ⟨.jcc .e 18#64, 2⟩]
def powerLatchCode : List Instr :=
  [Crypto.X25519.Invert.X86_64.decrement, ⟨.jcc .ge (-66#64), 2⟩]
def powerOutputCode : List Instr :=
  (List.range 4).flatMap (fun i => [loadLocal .rax (32+8*i), storeOutput .rax (8*i)])

set_option maxRecDepth 8192 in
theorem encode_decodes :
    ((encodeImage.drop 0).take 7).mapM pointDecode = some encodeSave ∧
    ((encodeImage.drop 7).take 5).mapM pointDecode = some encodePowerArgs ∧
    ((encodeImage.drop 13).take 3).mapM pointDecode = some encodeXArgs ∧
    ((encodeImage.drop 17).take 3).mapM pointDecode = some encodeYArgs ∧
    ((encodeImage.drop 21).take 2).mapM pointDecode = some (encodeFreezeArgs 32) ∧
    ((encodeImage.drop 24).take 2).mapM pointDecode = some (encodeFreezeArgs 64) ∧
    ((encodeImage.drop 27).take 11).mapM pointDecode = some encodeFinishCode ∧
    ((encodeImage.drop 38).take 8).mapM pointDecode = some encodeRestore ∧
    decodeAt pointDecode encodeImage 34 = some (seedCall (1296#64 - 39#64)) ∧
    decodeAt pointDecode encodeImage 50 = some (seedCall (1664#64 - 55#64)) ∧
    decodeAt pointDecode encodeImage 67 = some (seedCall (1664#64 - 72#64)) ∧
    decodeAt pointDecode encodeImage 82 = some (seedCall (1520#64 - 87#64)) ∧
    decodeAt pointDecode encodeImage 97 = some (seedCall (1520#64 - 102#64)) := by decide +kernel

set_option maxRecDepth 8192 in
theorem power_decodes :
    ((powerImage.drop 0).take 7).mapM pointDecode = some powerSave ∧
    ((powerImage.drop 7).take 15).mapM pointDecode = some powerSetup ∧
    ((powerImage.drop 22).take 3).mapM pointDecode = some powerSquareArgs ∧
    ((powerImage.drop 26).take 4).mapM pointDecode = some powerProbeLoad ∧
    ((powerImage.drop 30).take 1).mapM pointDecode = some [powerShift] ∧
    ((powerImage.drop 31).take 2).mapM pointDecode = some powerProbeTest ∧
    ((powerImage.drop 33).take 3).mapM pointDecode = some powerProductArgs ∧
    ((powerImage.drop 37).take 2).mapM pointDecode = some powerLatchCode ∧
    ((powerImage.drop 39).take 8).mapM pointDecode = some powerOutputCode ∧
    ((powerImage.drop 48).take 8).mapM pointDecode = some powerRestore ∧
    decodeAt pointDecode powerImage 111 = some (seedCall (368#64 - 116#64)) ∧
    decodeAt pointDecode powerImage 151 = some (seedCall (368#64 - 156#64)) := by decide +kernel

def powerStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def powerStatusReady (s : Cpu) := step powerStatus s
def powerNativeRestore : List Instr := powerStatus :: powerRestore

theorem powerStatus_frame (s : Cpu) (live : s.ms = none) :
    (powerStatusReady s).mem = s.mem ∧ (powerStatusReady s).regs.get .rsp = s.regs.get .rsp ∧
      (powerStatusReady s).rip = s.rip + 2#64 ∧ (powerStatusReady s).ms = none := by
  simp [powerStatusReady, powerStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Regs.get_set_ne]

theorem powerStatus_decodes : decodeAt pointDecode powerImage 197 = some powerStatus := by decide +kernel

end Crypto.Ed25519.PublicKey.X86_64
