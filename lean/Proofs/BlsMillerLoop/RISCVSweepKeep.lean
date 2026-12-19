import Proofs.BlsMillerLoop.RISCVSweepEffect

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

structure InPass (s t : Crypto.RISCV64.CPU) : Prop where
  s9 : t.reg 9 = s.reg 9
  s20 : t.reg 20 = s.reg 20
  s18 : t.reg 18 = s.reg 18
  s19 : t.reg 19 = s.reg 19
  s21 : t.reg 21 = s.reg 21
  s22 : t.reg 22 = s.reg 22
  s25 : t.reg 25 = s.reg 25
  s3 : t.reg 3 = s.reg 3
  s4 : t.reg 4 = s.reg 4
  s8 : t.reg 8 = s.reg 8
  s26 : t.reg 26 = s.reg 26
  s27 : t.reg 27 = s.reg 27

variable {s t u : Crypto.RISCV64.CPU} {b : Buffers} {base : Word} {i : Nat}

theorem Carried.pass (h : Carried s t) : InPass s t :=
  ⟨h.s9,h.s20,h.s18,h.s19,h.s21,h.s22,h.s25,h.s3,h.s4,h.s8,h.s26,h.s27⟩

theorem InPass.trans (a : InPass s t) (b : InPass t u) : InPass s u :=
  ⟨b.s9.trans a.s9,b.s20.trans a.s20,b.s18.trans a.s18,b.s19.trans a.s19,b.s21.trans a.s21,b.s22.trans a.s22,b.s25.trans a.s25,b.s3.trans a.s3,b.s4.trans a.s4,b.s8.trans a.s8,b.s26.trans a.s26,b.s27.trans a.s27⟩

theorem bump_saved (s : Crypto.RISCV64.CPU) : InPass s (execute bump s) := by
  constructor <;> simp (config := {decide := true}) [bump,execute,scalar_step,Instruction.step,CPU.reg,CPU.advance,CPU.put]

def SweepMemory (s : Crypto.RISCV64.CPU) := s.mem

structure Advanced (phase : Sweep) (base : Word) (b : Buffers) (i : Nat) (s t : Crypto.RISCV64.CPU) : Prop where
  kept : InPass s t
  stack : t.reg 2 = s.reg 2
  row : t.reg 23 = b.row (i+1)
  count : t.reg 24 = BitVec.ofNat 64 (b.count - (i+1))
  pc : t.pc = base + BitVec.ofNat 64 (phase.next i b.count)
  mem : memory t = SweepMemory s


theorem Sweep.advanced (phase : Sweep) (v : b.Valid) (hi : i < b.count)
    (pos : s.pc = base + BitVec.ofNat 64 phase.bumpAt)
    (row : s.reg 23 = b.row i) (left : s.reg 24 = BitVec.ofNat 64 (b.count - i)) :
    Advanced phase base b i s (phase.advance s) := by
  obtain ⟨a,b',_⟩ := next_row v hi row left
  obtain ⟨_,_,_,sp,m⟩ := bumped s
  rw [phase.effect v hi pos row left]
  have h := bump_saved s
  exact ⟨⟨h.s9,h.s20,h.s18,h.s19,h.s21,h.s22,h.s25,h.s3,h.s4,h.s8,h.s26,h.s27⟩,sp,a,b',rfl,m⟩

#print axioms Carried.pass
#print axioms InPass.trans
#print axioms bump_saved
#print axioms Sweep.advanced

end Crypto.BlsMillerLoop.RISCV64
