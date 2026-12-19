import Proofs.BlsMillerLoop.RISCVInitialize

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)

structure Fixed (s t : Crypto.RISCV64.CPU) : Prop where
  s9 : t.reg 9 = s.reg 9
  s20 : t.reg 20 = s.reg 20
  s18 : t.reg 18 = s.reg 18
  s19 : t.reg 19 = s.reg 19
  s3 : t.reg 3 = s.reg 3
  s4 : t.reg 4 = s.reg 4
  s8 : t.reg 8 = s.reg 8
  s26 : t.reg 26 = s.reg 26
  s27 : t.reg 27 = s.reg 27

structure Arguments (b : Buffers) (s : Crypto.RISCV64.CPU) : Prop extends Pointers b s where
  pairs : s.reg 18 = b.pairs
  size : s.reg 19 = BitVec.ofNat 64 b.count

structure Index (i : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  idx : s.reg 22 = BitVec.ofNat 64 i
  parameter : s.reg 21 = BlsMillerLoop.parameter

variable {s t u : Crypto.RISCV64.CPU} {i : Nat} {b : Buffers}

theorem Fixed.refl (s : Crypto.RISCV64.CPU) : Fixed s s := by constructor <;> rfl

theorem InPass.fixed (h : InPass s t) : Fixed s t :=
  ⟨h.s9,h.s20,h.s18,h.s19,h.s3,h.s4,h.s8,h.s26,h.s27⟩

theorem Fixed.trans (h : Fixed s t) (g : Fixed t u) : Fixed s u :=
  ⟨g.s9.trans h.s9,g.s20.trans h.s20,g.s18.trans h.s18,g.s19.trans h.s19,g.s3.trans h.s3,g.s4.trans h.s4,g.s8.trans h.s8,g.s26.trans h.s26,g.s27.trans h.s27⟩

theorem Arguments.keep (a : Arguments b s) (h : Fixed s t) : Arguments b t :=
  ⟨⟨h.s9.trans a.acc,h.s20.trans a.work⟩,h.s18.trans a.pairs,h.s19.trans a.size⟩

theorem Index.keep (h : Index i s) (p : InPass s t) : Index i t :=
  ⟨p.s22.trans h.idx,p.s21.trans h.parameter⟩

def xAddr (base : Word) := base + BitVec.ofInt 64 riscvXDelta

def setupBits : List Op :=
  locate 5 (riscvXDelta-184) ++ [scalar (.load .double 21 5 0) 4,scalar (.addi 22 0 62) 4]

theorem bits_checked : checkFragment (seedEnd true) setupBits = true := by decide +kernel

structure FirstBit (base : Word) (s t : Crypto.RISCV64.CPU) : Prop where
  fixed : Fixed s t
  index : Index 62 t
  pc : t.pc = base + 200#64
  sp : t.reg 2 = s.reg 2
  mem : t.mem = s.mem


theorem first_bit (base : Word) (s : Crypto.RISCV64.CPU) (pc : s.pc = base + 184#64)
    (value : s.mem.read64 (xAddr base) = parameter) :
    FirstBit base s (execute setupBits s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [setupBits,locate,execute,Instruction.step,CPU.reg,CPU.put,CPU.advance]
  · constructor <;> simp (config := {decide := true}) [setupBits,locate,execute,Instruction.step,CPU.reg,
      CPU.put,CPU.advance,Crypto.RISCV64.Width.load,pc,BitVec.add_assoc]
    exact value
  all_goals simp (config := {decide := true}) [setupBits,locate,execute,Instruction.step,CPU.reg,CPU.put,CPU.advance,pc,BitVec.add_assoc]

#print axioms Fixed.refl
#print axioms InPass.fixed
#print axioms Fixed.trans
#print axioms Arguments.keep
#print axioms Index.keep
#print axioms bits_checked
#print axioms first_bit

end Crypto.BlsMillerLoop.RISCV64
