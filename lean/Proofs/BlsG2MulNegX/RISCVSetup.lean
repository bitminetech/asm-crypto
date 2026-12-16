import Proofs.BlsG2MulNegX.RISCVNegResources
import Proofs.BlsG2MulNegX.RISCVRelease
import Proofs.BlsG2MulNegX.RISCVPublic

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.Baseline (Region)
variable {base : Addr} {c : Invocation base} {s t : CPU}

open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.BlsG2Mul.Standard.RISCV64 (observations_count)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2MulNegXImage

structure Same (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  src : point s = point t
  dst : pos s = pos t
  out : neg s = neg t
  link : s.reg 1 = t.reg 1

theorem Same.frameEq (a : Same s t) : (frame s).base = (frame t).base := by
  simp only [frame,a.stack]

structure JumpEffect (s t : CPU) (pc link : Addr) : Prop where
  target : t.pc = pc
  ret : t.reg 1 = link
  sp : t.reg 2 = s.reg 2
  s0 : t.reg 8 = s.reg 8
  s1 : t.reg 9 = s.reg 9
  s2 : t.reg 18 = s.reg 18
  src : t.reg 10 = s.reg 10
  key : t.reg 11 = s.reg 11
  dst : t.reg 12 = s.reg 12
  mem : t.mem = s.mem

theorem mul_jump (a : Addr) (pc : s.pc = a+40#64) :
    JumpEffect s (execute [mulJump] s) (mulBase a) (a+44#64) := by
  constructor
  · change s.pc + BitVec.ofInt 64 (riscvMulDelta-40) = _
    rw [pc,BitVec.add_assoc]
    rfl
  all_goals simp (config := {decide := true}) [mulJump,jump,execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, pc, BitVec.add_assoc]

theorem neg_jump (a : Addr) (pc : s.pc = a+48#64) :
    JumpEffect s (execute [negJump] s) (negBase a) (a+52#64) := by
  constructor
  · change s.pc + BitVec.ofInt 64 (riscvNegDelta-48) = _
    rw [pc,BitVec.add_assoc]
    rfl
  all_goals simp (config := {decide := true}) [negJump,jump,execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, pc, BitVec.add_assoc]

theorem args_s0 (s : CPU) : (execute arguments s).reg 8 = s.reg 8 := by
  simp (config := {decide := true}) [arguments,execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, BitVec.add_assoc]

theorem mid_effect (s : CPU) :
    let t := execute middle s
    t.pc = s.pc+4#64 ∧ t.reg 2 = s.reg 2 ∧ t.reg 8 = s.reg 8 ∧
    t.reg 10 = s.reg 9 ∧ t.reg 11 = s.reg 18 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [middle,execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, BitVec.add_assoc]

def start (s : CPU) := execute enter s
def prepared (s : CPU) := execute arguments (start s)
def first (s : CPU) := execute [mulJump] (prepared s)
def next (s : CPU) := execute middle s
def second (s : CPU) := execute [negJump] (next s)
def finalState (s : CPU) := execute leave s
def startEvents (s : CPU) := (observations enter s ++ observations arguments (start s)) ++
  observations [mulJump] (prepared s)
def nextEvents (s : CPU) := observations middle s ++ observations [negJump] (next s)

attribute [local irreducible] execute

theorem start_pc (s : CPU) : (start s).pc = s.pc+26#64 := (capture s).2.2

theorem prepared_pc (s : CPU) : (prepared s).pc = s.pc+40#64 := by
  have pc : (prepared s).pc = (start s).pc+14#64 := (args_effect (start s)).2.2.2.2.2.2.2
  rw [pc,start_pc,BitVec.add_assoc]
  rfl

theorem start_public (a : Same s t) : startEvents s = startEvents t := by
  unfold startEvents
  rw [enter_public a.pc a.stack,arguments_public (by rw [start_pc,start_pc,a.pc] : (start s).pc = (start t).pc),
    mulJump_public (by rw [prepared_pc,prepared_pc,a.pc] : (prepared s).pc = (prepared t).pc)]

theorem next_public (a : s.pc = t.pc) : nextEvents s = nextEvents t := by
  have pc (u : CPU) : (next u).pc = u.pc+4#64 := (mid_effect u).1
  unfold nextEvents
  rw [middle_public a,negJump_public (by rw [pc,pc,a] : (next s).pc = (next t).pc)]

#print axioms mul_jump
#print axioms start_public
end Crypto.BlsG2MulNegX.RISCV64
