import Proofs.KzgBatchInverse.RISCVCapture
import Proofs.BlsG1Neg.CopyMemory

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.Kzg.BatchInverse.Image (riscvOneDelta)
open Crypto.BlsG1Neg (copyRegion copiedMemory copied_words_memory)
open Crypto.HMACSHA256.ARM64 (writeWords)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def oneAddress (base : Addr) := base + BitVec.ofInt 64 riscvOneDelta
def selectOne := [scalar (.auipc 29 (-8192)) 4,scalar (.addi 29 29 0x664) 4,scalar (.addi 29 29 40) 4]
def copyWord (off : Addr) := [scalar (.load .double 28 29 off) 4,scalar (.store .double 28 2 off) 2]
def copyOne := copyWord 0 ++ copyWord 8 ++ copyWord 16 ++ copyWord 24
def clear := [scalar (.addi 20 0 0) 2]

theorem setup_bytes : setup = selectOne ++ copyOne ++ clear := by decide +kernel

def selected (s : CPU) := (s.put 29#5 (s.pc + BitVec.ofInt 64 (riscvOneDelta-36))).advance 12

theorem select_effect (s : CPU) : execute selectOne s = selected s := by
  simp (config := {decide := true}) [selectOne,selected,execute,scalar,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc,riscvOneDelta]

def copied (s : CPU) (off : Addr) : CPU :=
  let x := s.mem.read64 (s.reg 29#5 + off)
  {s with regs := (s.put 28#5 x).regs, pc := s.pc + 6#64, mem := s.mem.write64 (s.reg 2#5 + off) x}

theorem copy_effect (s : CPU) (off : Addr) : execute (copyWord off) s = copied s off := by
  simp (config := {decide := true}) [copyWord,copied,execute,scalar,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,CPU.write,BitVec.add_assoc,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store]

theorem clear_effect (s : CPU) : execute clear s = (s.put 20#5 0#64).advance 2 := by
  simp (config := {decide := true}) [clear,execute,scalar,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg]

theorem append_ops (a b : List Op) (s : CPU) : execute (a++b) s = execute b (execute a s) := by
  simp only [execute,List.foldl_append]

def inserted (s : CPU) := copied (copied (copied (copied s 0) 8) 16) 24

theorem insert_effect (s : CPU) : execute copyOne s = inserted s := by
  simp only [copyOne,append_ops,copy_effect,inserted]

theorem insert_memory (s : CPU) :
    (inserted s).mem = copiedMemory 4 s.mem (s.reg 29#5) (s.reg 2#5) := by
  simp (config := {decide := true}) [inserted,copied,copiedMemory,CPU.reg,CPU.put,BitVec.add_assoc]


structure Setup (base : Addr) (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5
  source : t.reg 18#5 = s.reg 18#5
  dest : t.reg 9#5 = s.reg 9#5
  count : t.reg 19#5 = s.reg 19#5
  index : t.reg 20#5 = 0#64
  memory : t.mem = writeWords s.mem (s.reg 2#5)
    (fun i => s.mem.read64 (oneAddress base + BitVec.ofNat 64 (8 * i))) 4
  pc : t.pc = base + 74#64

theorem setup_effect (base : Addr) (s : CPU) (pc : s.pc = base + 36#64)
    (src : (copyRegion (oneAddress base) 4).Valid)
    (dst : (copyRegion (s.reg 2#5) 4).Valid)
    (sep : (copyRegion (oneAddress base) 4).Disjoint (copyRegion (s.reg 2#5) 4)) :
    Setup base s (execute setup s) := by
  have a : (selected s).reg 29#5 = oneAddress base := by
    simp (config := {decide := true}) [selected,CPU.reg,CPU.put,CPU.advance,pc,BitVec.add_assoc,oneAddress,riscvOneDelta]
  have b : (selected s).reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [selected,CPU.reg,CPU.put,CPU.advance]
  have h := insert_memory (selected s)
  rw [a,b,copied_words_memory _ _ _ _ src dst sep] at h
  rw [setup_bytes,append_ops,append_ops,select_effect,insert_effect,clear_effect]
  refine ⟨?_,?_,?_,?_,?_,h,?_⟩
  all_goals simp (config := {decide := true}) [CPU.advance,CPU.reg,CPU.put,
    inserted,copied,selected,pc,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.RISCV64
