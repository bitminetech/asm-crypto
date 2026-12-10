import Proofs.BlsFpToBytes.RISCVStandardCode
import Proofs.BlsFpCanonical.RISCVStandardFrame

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpToBytes.Standard
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (frameBase framed frameMemory frame_enter)

def prepare : List Op := [scalar (.add 9 0 11) 2, scalar (.addi 0 0 0) 2, scalar (.add 11 0 2) 2]

def prepared (s : CPU) : CPU :=
  {(((s.put 9#5 (s.reg 11#5)).put 0#5 0#64).put 11#5 (s.reg 2#5)) with pc := s.pc + 6#64}

def entered (s : CPU) : CPU := prepared (framed s)
def called (s : CPU) : CPU := call.step (entered s)
def canonicalBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvCanonicalDelta
def continueAt (base : Addr) : Addr := base + 38#64

theorem prepare_effect (s : CPU) : execute prepare s = prepared s := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [prepare, execute, prepared, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance, CPU.reg, zero, BitVec.add_assoc]

theorem entry_effect (s : CPU) : execute beforeCall s = entered s := by
  change execute (Crypto.BlsFpCanonical.RISCV64.StandardCall.prologue ++ prepare) s = _
  rw [execute_append, frame_enter, prepare_effect]
  rfl

structure EntryFacts (s : CPU) : Prop where
  pc : (entered s).pc = s.pc + 34#64
  sp : (entered s).reg 2#5 = frameBase s
  source : (entered s).reg 10#5 = s.reg 10#5
  destination : (entered s).reg 11#5 = frameBase s
  retained : (entered s).reg 9#5 = s.reg 11#5
  memory : (entered s).mem = frameMemory s

theorem entry_facts (s : CPU) : EntryFacts s := by
  constructor <;> simp (config := {decide := true}) [entered, prepared, framed, CPU.put, CPU.reg, BitVec.add_assoc]

theorem call_effect (base : Addr) (s : CPU) (atCall : s.pc = base + 34#64) :
    call.step s = {(s.put 1#5 (continueAt base)) with pc := canonicalBase base} := by
  simp [call, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, canonicalBase, continueAt, riscvCanonicalDelta, riscvCallOffset, atCall, BitVec.add_assoc]

end Crypto.BlsFpToBytes.RISCV64.StandardCall
