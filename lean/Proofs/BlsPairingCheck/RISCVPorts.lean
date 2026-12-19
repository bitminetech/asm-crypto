import Proofs.BlsPairingCheck.Ranges
import Proofs.BlsMillerLoop.RISCVStep
import Proofs.BlsG1Affine.RISCVInvocation
import Proofs.BlsG2Affine.RISCVInvocation
import Proofs.BlsFp12Conjugate.RISCVInvocation
import Proofs.BlsFp12MulStandard.RISCVInvocation

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (stackRegion)

def memory (s : Crypto.RISCV64.CPU) : Arm64.Memory := BlsMillerLoop.RISCV64.memory s

def buffers (s : Crypto.RISCV64.CPU) : Layout :=
  ⟨s.reg 10,s.reg 11,s.reg 12,((memory s).read64 (s.reg 10)).toNat⟩

def stack (s : Crypto.RISCV64.CPU) : Stack := ⟨s.reg 2,112,0,3840⟩

variable {s : Crypto.RISCV64.CPU} {l : Layout} {i k : Nat} {st : Stack}

theorem stack_total (s : Crypto.RISCV64.CPU) : (stack s).size = 3952 := rfl

theorem buffers_count (s : Crypto.RISCV64.CPU) :
    (memory s).read64 (buffers s).pairs = BitVec.ofNat 64 (buffers s).count := by
  simp [buffers]

structure G1Args (l : Layout) (i k : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  input : s.reg 10 = l.current i
  output : s.reg 11 = l.row k + 192#64

theorem G1Args.source (h : G1Args l i k s) : BlsG1Affine.RISCV64.inputArea s = l.g1Source i := by
  change (⟨s.reg 10,144⟩ : Region) = _
  rw [h.input]
  rfl

theorem G1Args.dest (h : G1Args l i k s) : BlsG1Affine.RISCV64.outputArea s = l.g1Dest k := by
  change (⟨s.reg 11,96⟩ : Region) = _
  rw [h.output]
  rfl

structure G2Args (l : Layout) (i k : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  input : s.reg 10 = l.current i + 144#64
  output : s.reg 11 = l.row k

theorem G2Args.source (h : G2Args l i k s) : BlsG2Affine.RISCV64.inputArea s = l.g2Source i := by
  change (⟨s.reg 10,288⟩ : Region) = _
  rw [h.input]
  rfl

theorem G2Args.dest (h : G2Args l i k s) : BlsG2Affine.RISCV64.outputArea s = l.g2Dest k := by
  change (⟨s.reg 11,192⟩ : Region) = _
  rw [h.output]
  rfl

structure MillerArgs (l : Layout) (k : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  output : s.reg 10 = l.temp
  input : s.reg 11 = l.queue
  count : s.reg 12 = BitVec.ofNat 64 k
  pool : s.reg 13 = l.pool

theorem MillerArgs.buffers (h : MillerArgs l k s) (small : k ≤ 4) :
    BlsMillerLoop.RISCV64.buffers s = l.loop k := by
  rw [BlsMillerLoop.RISCV64.buffers,h.output,h.input,h.count,h.pool,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2^64)]
  rfl

structure ConjArgs (l : Layout) (s : Crypto.RISCV64.CPU) : Prop where
  input : s.reg 10 = l.temp
  output : s.reg 11 = l.queue

structure MulArgs (l : Layout) (s : Crypto.RISCV64.CPU) : Prop where
  left : s.reg 10 = l.work
  right : s.reg 11 = l.queue
  output : s.reg 12 = l.temp

structure FinalArgs (l : Layout) (s : Crypto.RISCV64.CPU) : Prop where
  input : s.reg 10 = l.work
  work : s.reg 11 = l.queue
  output : s.reg 12 = l.temp

theorem g1_stack (s : Crypto.RISCV64.CPU) : BlsG1Affine.RISCV64.frame s = stackRegion (s.reg 2) 1376 := rfl

theorem g2_stack (s : Crypto.RISCV64.CPU) : BlsG2Affine.RISCV64.frame s = stackRegion (s.reg 2) 1648 := rfl

theorem miller_stack (s : Crypto.RISCV64.CPU) : (BlsMillerLoop.RISCV64.stack s).full = stackRegion (s.reg 2) 2896 := rfl

theorem conj_stack (s : Crypto.RISCV64.CPU) : BlsFp12Conjugate.RISCV64.stack s = stackRegion (s.reg 2) 336 := rfl

theorem mul_stack (s : Crypto.RISCV64.CPU) : BlsFp12MulStandard.RISCV64.frame s = stackRegion (s.reg 2) 3104 := rfl

theorem stack_room (s : Crypto.RISCV64.CPU) :
    1376 ≤ (stack s).depth ∧
    1648 ≤ (stack s).depth ∧
    2896 ≤ (stack s).depth ∧
    336 ≤ (stack s).depth ∧
    3104 ≤ (stack s).depth := by
  change 1376 ≤ 3840 ∧ 1648 ≤ 3840 ∧ 2896 ≤ 3840 ∧ 336 ≤ 3840 ∧ 3104 ≤ 3840
  decide

#print axioms stack_total
#print axioms buffers_count
#print axioms G1Args.source
#print axioms G1Args.dest
#print axioms G2Args.source
#print axioms G2Args.dest
#print axioms MillerArgs.buffers
#print axioms g1_stack
#print axioms g2_stack
#print axioms miller_stack
#print axioms conj_stack
#print axioms mul_stack
#print axioms stack_room

end Crypto.BlsPairingCheck.RISCV64
