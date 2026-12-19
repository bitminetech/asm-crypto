import Proofs.BlsPairingCheck.Ranges
import Proofs.BlsMillerLoop.ARMStep
import Proofs.BlsG1Affine.ARMInvocation
import Proofs.BlsG2Affine.ARMInvocation
import Proofs.BlsFp12Conjugate.ARMInvocation
import Proofs.BlsFp12MulStandard.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (stackRegion)

def memory (s : Arm64.State) : Arm64.Memory := BlsMillerLoop.ARM64.memory s

def buffers (s : Arm64.State) : Layout :=
  ⟨s.readReg64 .x0,s.readReg64 .x1,s.readReg64 .x2,((memory s).read64 (s.readReg64 .x0)).toNat⟩

def stack (s : Arm64.State) : Stack := ⟨s.sp,96,0,3760⟩

variable {s : Arm64.State} {l : Layout} {i k : Nat} {st : Stack}

theorem stack_total (s : Arm64.State) : (stack s).size = 3856 := rfl

theorem buffers_count (s : Arm64.State) :
    (memory s).read64 (buffers s).pairs = BitVec.ofNat 64 (buffers s).count := by
  simp [buffers]

structure G1Args (l : Layout) (i k : Nat) (s : Arm64.State) : Prop where
  input : s.readReg64 .x0 = l.current i
  output : s.readReg64 .x1 = l.row k + 192#64

theorem G1Args.source (h : G1Args l i k s) : BlsG1Affine.ARM64.inputArea s = l.g1Source i := by
  change (⟨s.readReg64 .x0,144⟩ : Region) = _
  rw [h.input]
  rfl

theorem G1Args.dest (h : G1Args l i k s) : BlsG1Affine.ARM64.outputArea s = l.g1Dest k := by
  change (⟨s.readReg64 .x1,96⟩ : Region) = _
  rw [h.output]
  rfl

structure G2Args (l : Layout) (i k : Nat) (s : Arm64.State) : Prop where
  input : s.readReg64 .x0 = l.current i + 144#64
  output : s.readReg64 .x1 = l.row k

theorem G2Args.source (h : G2Args l i k s) : BlsG2Affine.ARM64.inputArea s = l.g2Source i := by
  change (⟨s.readReg64 .x0,288⟩ : Region) = _
  rw [h.input]
  rfl

theorem G2Args.dest (h : G2Args l i k s) : BlsG2Affine.ARM64.outputArea s = l.g2Dest k := by
  change (⟨s.readReg64 .x1,192⟩ : Region) = _
  rw [h.output]
  rfl

structure MillerArgs (l : Layout) (k : Nat) (s : Arm64.State) : Prop where
  output : s.readReg64 .x0 = l.temp
  input : s.readReg64 .x1 = l.queue
  count : s.readReg64 .x2 = BitVec.ofNat 64 k
  pool : s.readReg64 .x3 = l.pool

theorem MillerArgs.buffers (h : MillerArgs l k s) (small : k ≤ 4) :
    BlsMillerLoop.ARM64.buffers s = l.loop k := by
  rw [BlsMillerLoop.ARM64.buffers,h.output,h.input,h.count,h.pool,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2^64)]
  rfl

structure ConjArgs (l : Layout) (s : Arm64.State) : Prop where
  input : s.readReg64 .x0 = l.temp
  output : s.readReg64 .x1 = l.queue

structure MulArgs (l : Layout) (s : Arm64.State) : Prop where
  left : s.readReg64 .x0 = l.work
  right : s.readReg64 .x1 = l.queue
  output : s.readReg64 .x2 = l.temp

structure FinalArgs (l : Layout) (s : Arm64.State) : Prop where
  input : s.readReg64 .x0 = l.work
  work : s.readReg64 .x1 = l.queue
  output : s.readReg64 .x2 = l.temp

theorem g1_stack (s : Arm64.State) : BlsG1Affine.ARM64.frame s = stackRegion (s.sp) 1280 := rfl

theorem g2_stack (s : Arm64.State) : BlsG2Affine.ARM64.frame s = stackRegion (s.sp) 1552 := rfl

theorem miller_stack (s : Arm64.State) : (BlsMillerLoop.ARM64.stack s).full = stackRegion (s.sp) 2912 := rfl

theorem conj_stack (s : Arm64.State) : BlsFp12Conjugate.ARM64.frameRegion s = stackRegion (s.sp) 96 := rfl

theorem mul_stack (s : Arm64.State) : BlsFp12MulStandard.ARM64.frame s = stackRegion (s.sp) 2992 := rfl

theorem stack_room (s : Arm64.State) :
    1280 ≤ (stack s).depth ∧
    1552 ≤ (stack s).depth ∧
    2912 ≤ (stack s).depth ∧
    96 ≤ (stack s).depth ∧
    2992 ≤ (stack s).depth := by
  change 1280 ≤ 3760 ∧ 1552 ≤ 3760 ∧ 2912 ≤ 3760 ∧ 96 ≤ 3760 ∧ 2992 ≤ 3760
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

end Crypto.BlsPairingCheck.ARM64
