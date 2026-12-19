import Proofs.BlsPairingCheck.Ranges
import Proofs.BlsMillerLoop.X86Step
import Proofs.BlsG1Affine.X86Invocation
import Proofs.BlsG2Affine.X86Invocation
import Proofs.BlsFp12Conjugate.X86Invocation
import Proofs.BlsFp12MulStandard.X86Invocation

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (stackRegion)

def memory (s : X86.Cpu) : Arm64.Memory := BlsMillerLoop.X86_64.memory s

def buffers (s : X86.Cpu) : Layout :=
  ⟨s.regs.get .rdi,s.regs.get .rsi,s.regs.get .rdx,((memory s).read64 (s.regs.get .rdi)).toNat⟩

def stack (s : X86.Cpu) : Stack := ⟨s.regs.get .rsp,56,8,3624⟩

variable {s : X86.Cpu} {l : Layout} {i k : Nat} {st : Stack}

theorem stack_total (s : X86.Cpu) : (stack s).size = 3688 := rfl

theorem buffers_count (s : X86.Cpu) :
    (memory s).read64 (buffers s).pairs = BitVec.ofNat 64 (buffers s).count := by
  simp [buffers]

structure G1Args (l : Layout) (i k : Nat) (s : X86.Cpu) : Prop where
  input : s.regs.get .rdi = l.current i
  output : s.regs.get .rsi = l.row k + 192#64

theorem G1Args.source (h : G1Args l i k s) : BlsG1Affine.X86_64.inputArea s = l.g1Source i := by
  change (⟨s.regs.get .rdi,144⟩ : Region) = _
  rw [h.input]
  rfl

theorem G1Args.dest (h : G1Args l i k s) : BlsG1Affine.X86_64.outputArea s = l.g1Dest k := by
  change (⟨s.regs.get .rsi,96⟩ : Region) = _
  rw [h.output]
  rfl

structure G2Args (l : Layout) (i k : Nat) (s : X86.Cpu) : Prop where
  input : s.regs.get .rdi = l.current i + 144#64
  output : s.regs.get .rsi = l.row k

theorem G2Args.source (h : G2Args l i k s) : BlsG2Affine.X86_64.inputArea s = l.g2Source i := by
  change (⟨s.regs.get .rdi,288⟩ : Region) = _
  rw [h.input]
  rfl

theorem G2Args.dest (h : G2Args l i k s) : BlsG2Affine.X86_64.outputArea s = l.g2Dest k := by
  change (⟨s.regs.get .rsi,192⟩ : Region) = _
  rw [h.output]
  rfl

structure MillerArgs (l : Layout) (k : Nat) (s : X86.Cpu) : Prop where
  output : s.regs.get .rdi = l.temp
  input : s.regs.get .rsi = l.queue
  count : s.regs.get .rdx = BitVec.ofNat 64 k
  pool : s.regs.get .rcx = l.pool

theorem MillerArgs.buffers (h : MillerArgs l k s) (small : k ≤ 4) :
    BlsMillerLoop.X86_64.buffers s = l.loop k := by
  rw [BlsMillerLoop.X86_64.buffers,h.output,h.input,h.count,h.pool,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2^64)]
  rfl

structure ConjArgs (l : Layout) (s : X86.Cpu) : Prop where
  input : s.regs.get .rdi = l.temp
  output : s.regs.get .rsi = l.queue

structure MulArgs (l : Layout) (s : X86.Cpu) : Prop where
  left : s.regs.get .rdi = l.work
  right : s.regs.get .rsi = l.queue
  output : s.regs.get .rdx = l.temp

structure FinalArgs (l : Layout) (s : X86.Cpu) : Prop where
  input : s.regs.get .rdi = l.work
  work : s.regs.get .rsi = l.queue
  output : s.regs.get .rdx = l.temp

theorem g1_stack (s : X86.Cpu) : BlsG1Affine.X86_64.frame s = stackRegion (s.regs.get .rsp) 1208 := rfl

theorem g2_stack (s : X86.Cpu) : BlsG2Affine.X86_64.frame s = stackRegion (s.regs.get .rsp) 1512 := rfl

theorem miller_stack (s : X86.Cpu) : (BlsMillerLoop.X86_64.stack s).full = stackRegion (s.regs.get .rsp) 2776 := rfl

theorem conj_stack (s : X86.Cpu) : BlsFp12Conjugate.X86_64.stack s = stackRegion (s.regs.get .rsp) 192 := rfl

theorem mul_stack (s : X86.Cpu) : BlsFp12MulStandard.X86_64.frame s = stackRegion (s.regs.get .rsp) 2920 := rfl

theorem stack_room (s : X86.Cpu) :
    1208 ≤ (stack s).depth ∧
    1512 ≤ (stack s).depth ∧
    2776 ≤ (stack s).depth ∧
    192 ≤ (stack s).depth ∧
    2920 ≤ (stack s).depth := by
  change 1208 ≤ 3624 ∧ 1512 ≤ 3624 ∧ 2776 ≤ 3624 ∧ 192 ≤ 3624 ∧ 2920 ≤ 3624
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

end Crypto.BlsPairingCheck.X86_64
