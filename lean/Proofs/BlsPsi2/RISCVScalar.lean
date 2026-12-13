import Proofs.BlsPsi2.RISCVCode
import Proofs.ModularAdd.RISCVReplay
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.BlsPsi2.RISCVScalar

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (scalar)

def addImmediate (dst src : Reg) (offset : Addr) (width : Nat) : Op :=
  .core (scalar (.addi dst src offset) width)

def storeSlot (src : Reg) (offset : Addr) : Op :=
  .core (scalar (.store .double src 2 offset) 2)

def savedSlots : List (Addr × Reg) :=
  [(192, 1), (200, 8), (208, 9), (216, 18), (224, 19), (232, 20), (240, 21),
   (248, 22), (256, 23), (264, 24), (272, 25), (280, 26), (288, 27)]

def savePacket (slots : List (Addr × Reg)) : List Op :=
  slots.map (fun (off, r) => storeSlot r off)

def writeSaves (original : CPU) (sp : Addr) (slots : List (Addr × Reg)) : Arm64.Memory :=
  slots.foldl (fun mem (off, r) => mem.write64 (sp + off) (original.reg r)) original.mem

theorem step_addi (s : CPU) (a b : Reg) (imm : Addr) (n : Nat) :
    (addImmediate a b imm n).step s = (s.advance n).put a (s.reg b + imm) := rfl

theorem step_store (s : CPU) (r : Reg) (off : Addr) :
    (storeSlot r off).step s = (s.advance 2).write (s.mem.write64 (s.reg 2 + off) (s.reg r)) := rfl

def xorWords (dst a b : Reg) : Op := .core (scalar (.xor dst a b) 2)
def andWords (dst a b : Reg) : Op := .core (scalar (.and dst a b) 2)
def loadWord (dst src : Reg) (off : Addr) : Op := .core (scalar (.load .double dst src off) 2)
def saveWord (src dst : Reg) (off : Addr) : Op := .core (scalar (.store .double src dst off) 2)

theorem load_step (s : CPU) (d r : Reg) (off : Addr) :
    (loadWord d r off).step s = (s.advance 2).put d (s.mem.read64 (s.reg r + off)) := rfl

theorem store_step (s : CPU) (src dst : Reg) (off : Addr) :
    (saveWord src dst off).step s = (s.advance 2).write (s.mem.write64 (s.reg dst + off) (s.reg src)) := rfl

theorem xor_step (s : CPU) (d a b : Reg) :
    (xorWords d a b).step s = (s.advance 2).put d (s.reg a ^^^ s.reg b) := rfl

theorem and_step (s : CPU) (d a b : Reg) :
    (andWords d a b).step s = (s.advance 2).put d (s.reg a &&& s.reg b) := rfl

theorem selection_load_accesses (s : CPU) (d r : Reg) (off : Addr) :
    (loadWord d r off).accesses s = [.fetch s.pc 2, .read (s.reg r + off) .double] := rfl

theorem selection_store_accesses (s : CPU) (r d : Reg) (off : Addr) :
    (saveWord r d off).accesses s = [.fetch s.pc 2, .write (s.reg d + off) .double] := rfl

theorem selection_xor_accesses (s : CPU) (d a b : Reg) :
    (xorWords d a b).accesses s = [.fetch s.pc 2] := rfl

theorem selection_and_accesses (s : CPU) (d a b : Reg) :
    (andWords d a b).accesses s = [.fetch s.pc 2] := rfl

end Crypto.BlsPsi2.RISCVScalar
