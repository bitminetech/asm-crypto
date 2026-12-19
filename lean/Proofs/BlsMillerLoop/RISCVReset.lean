import Proofs.BlsMillerLoop.RISCVRunPass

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
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def resetOp := scalar (.addi 25 0 0) 2
def reset (s : CPU) := execute [resetOp] s
def resetTrace (s : CPU) := observations [resetOp] s

theorem reset_checked : checkFragment 242 [resetOp] = true := by decide +kernel

theorem reset_public (pc : s.pc = t.pc) : resetTrace s = resetTrace t := by
  simp [resetTrace,resetOp,observations,Op.accesses,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc]

theorem Engine.resetMode (a : Engine start b k m s) (p : s.pc = start.pc + 242#64)
    (idx : Index i s) (vs : Holds b (memory s) v) :
    Path start s (resetTrace s) (reset s) ∧ Engine start b k m (reset s) ∧
    Fixed s (reset s) ∧ PassFrame b k (memory s) (memory (reset s)) ∧
    (reset s).pc = start.pc + BitVec.ofNat 64 (passStart false) ∧
    Index i (reset s) ∧ Holds b (memory (reset s)) v ∧ Mode false (reset s) := by
  have path : Path start s (resetTrace s) (reset s) :=
    .wrapper (fragment_observations reset_checked p a.active.placed.wrapper ⟨rfl,trivial⟩)
  have shape : reset s = (s.advance 2).put 25 0#64 := by
    simp [reset,resetOp,execute,scalar_step,Instruction.step,show s.reg 0#5 = 0#64 from reg_zero s]
  have eq : memory (reset s) = memory s := by rw [shape];rfl
  have frame : PassFrame b k (memory s) (memory (reset s)) := by rw [eq];exact (Impact.refl _ _ _).passFrame
  have kept : Fixed s (reset s) := by
    rw [shape];constructor <;> simp [CPU.advance,CPU.put,CPU.reg]
  have active := a.active.advance path (by rw [shape];simp [CPU.advance,CPU.put,CPU.reg])
  refine ⟨path,a.after active path kept frame,kept,frame,?_,?_,by rw [eq];exact vs,?_⟩
  · rw [shape];simp [CPU.put,CPU.advance,p,BitVec.add_assoc,passStart]
  · obtain ⟨h,g⟩ := idx
    rw [shape]
    constructor <;> simp [CPU.advance,CPU.put,CPU.reg,← h,← g]
  · rw [shape];simp [Mode,CPU.advance,CPU.put,CPU.reg]

#print axioms reset_checked
#print axioms reset_public
#print axioms Engine.resetMode

end Crypto.BlsMillerLoop.RISCV64
