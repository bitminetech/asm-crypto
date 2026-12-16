import Proofs.KzgFft.RISCVIndices

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

def adjust (inv : Bool) := direction ++ if inv then invertIndex else []

def Adjusted (s t : CPU) (root : BitVec 64) :=
   t.mem = s.mem ∧ t.pc = s.pc + 16#64 ∧
  t.reg 29#5 = root ∧
  t.reg 2#5 = s.reg 2#5 ∧
  t.reg 8#5 = s.reg 8#5 ∧
  t.reg 9#5 = s.reg 9#5 ∧
  t.reg 18#5 = s.reg 18#5 ∧
  t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧
  t.reg 21#5 = s.reg 21#5 ∧
  t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧
  t.reg 24#5 = s.reg 24#5 ∧
  t.reg 25#5 = s.reg 25#5 ∧
  t.reg 26#5 = s.reg 26#5 ∧
  t.reg 27#5 = s.reg 27#5

theorem adjust_effect (s : CPU) (inv : Bool)
    (flag : s.reg 20#5 = if inv then 1#64 else 0#64) :
    Adjusted s (runCode (adjust inv) s)
      (if inv then (s.reg 18#5 - s.reg 29#5) &&& (s.reg 18#5 - 1#64) else s.reg 29#5) := by
  cases inv <;> simp (config := {decide := true}) [CPU.reg] at flag <;>
    simp (config := {decide := true}) [Adjusted,adjust,direction_bytes,directionOps,invertIndex_bytes,
      invertIndexOps,runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
      Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.RISCV64.Branch.taken,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      CPU.reg,CPU.advance,CPU.put,flag,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem adjust_correct (s : CPU) (inv : Bool) (k i : Nat) (hk : k < 64) (hi : i < 2^k)
    (flag : s.reg 20#5 = if inv then 1#64 else 0#64)
    (size : s.reg 18#5 = BitVec.ofNat 64 (2^k)) (atRoot : s.reg 29#5 = BitVec.ofNat 64 i) :
    Adjusted s (runCode (adjust inv) s) (BitVec.ofNat 64 (rootIndex (2^k) i inv)) := by
  have h := adjust_effect s inv flag
  rw [size,atRoot,inverse_word hk hi] at h
  cases inv <;> exact h

#print axioms adjust_correct
end Crypto.Kzg.Fft.RISCV64
