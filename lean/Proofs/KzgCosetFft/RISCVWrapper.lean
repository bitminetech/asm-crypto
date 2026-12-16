import Proofs.KzgCosetFft.RISCVCode
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.CosetFft.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_zero)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode scalar move near_call_pc near_call_reg near_call_mem)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_sp)

@[local simp] private theorem register_projection
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (r : Reg) :
    (CPU.mk pc s.regs mem).reg r = s.reg r := rfl

@[local simp] private theorem register_after_put
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (w r : Reg) (value : Addr) :
    (CPU.mk pc (s.put w value).regs mem).reg r = (s.put w value).reg r := rfl


def saved (s : CPU) : CPU :=
  (((((framed 0 s).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put 19#5
    (s.reg 12#5)).put 20#5 (s.reg 13#5)).advance 8

def dispatched (s : CPU) (inv : Bool) : CPU :=
  ((saved s).put 5#5 (if inv then 1#64 else 0#64)).advance (if inv then 34 else 8)

theorem setup (s : CPU) :
    runCode ((Crypto.Kzg.FrInverse.RISCV64.frame 0).map Op.core ++
      [move 9 10,move 18 11,move 19 12,move 20 13]) s = saved s := by
  rw [Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append]
  have lifted (ops : List Crypto.X25519.Invert.RISCV64.Op) (u : CPU) :
      runCode (ops.map Op.core) u = Crypto.Kzg.FrInverse.RISCV64.run ops u := by
    induction ops generalizing u with
    | nil => rfl
    | cons head tail ih => exact ih (head.step u)
  rw [lifted, Crypto.Kzg.FrInverse.RISCV64.frame_effect]

  have arg (r : Reg) (hr : r ≠ 2#5) : (framed 0 s).reg r = s.reg r := by
    rw [(entered_frame_matches s).1]
    exact Crypto.HMACSHA256.RISCV64.enteredFrame_reg .key s _ hr
  simp (config := {decide := true}) [saved, runCode, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, arg, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, show s.reg 0#5 = 0#64 from reg_zero s, arg,  inputAddress, BitVec.add_assoc]


theorem dispatch_effect (s : CPU) (inv : Bool)
    (flag : (framed 0 s).mem.read64 (s.reg 13#5) = if inv then 1#64 else 0#64) :
    runCode (enterCode ++ [branch]) s = dispatched s inv := by
  have code : enterCode = ((Crypto.Kzg.FrInverse.RISCV64.frame 0).map Op.core ++
      [move 9 10,move 18 11,move 19 12,move 20 13]) ++ [scalar (.load .double 5 13 0) 4] := rfl
  rw [code,List.append_assoc,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,setup]
  have arg : (saved s).reg 13#5 = s.reg 13#5 := by
    simp (config := {decide := true}) [saved,CPU.advance,reg_put]
    rw [(entered_frame_matches s).1]
    exact Crypto.HMACSHA256.RISCV64.enteredFrame_reg .key s _ (by decide)
  have mem : (saved s).mem = (framed 0 s).mem := rfl
  cases inv <;> simp (config := {decide := true}) [branch,runCode,dispatched,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_zero,arg,mem,flag,Crypto.RISCV64.Width.load,Crypto.RISCV64.Branch.taken]
  all_goals simp [CPU.put,CPU.advance,BitVec.add_assoc,mem]

def firstShiftReady (base : Addr) (s : CPU) := (s.put 12#5 (inputAddress base riscvForwardFactor)).advance 8

theorem firstShift_effect (base : Addr) (s : CPU) (pc : s.pc = base + 44#64) :
    runCode firstShift s = firstShiftReady base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [firstShift,firstShiftReady,runCode, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]
  rfl


def secondFftReady (base : Addr) (s : CPU) := ((((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 18#5)).put 12#5 (s.reg 19#5)).put 13#5 (s.reg 20#5)).advance 8

theorem secondFft_effect (base : Addr) (s : CPU) (pc : s.pc = base + 56#64) :
    runCode secondFft s = secondFftReady base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [secondFft,secondFftReady,runCode, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]


def secondShiftReady (base : Addr) (s : CPU) := (((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 18#5)).put 12#5 (inputAddress base riscvInverseFactor)).advance 12

theorem secondShift_effect (base : Addr) (s : CPU) (pc : s.pc = base + 74#64) :
    runCode secondShift s = secondShiftReady base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [secondShift,secondShiftReady,runCode, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]
  rfl


end Crypto.Kzg.CosetFft.RISCV64
