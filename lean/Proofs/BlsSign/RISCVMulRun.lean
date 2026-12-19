import Proofs.BlsSign.RISCVRejected
import Proofs.BlsSign.RISCVMulNative
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsSign.RISCV64.Multiplier (mul_path mulRoute mul_count mul_public)

structure MulEffect (s t : CPU) : Prop where
  result : BlsG2Mul.Holds t.mem (BlsG2Mul.Standard.RISCV64.output s)
    (BlsG2Mul.reference (BlsG2Mul.Standard.RISCV64.inputScalar s) (BlsG2Mul.Standard.RISCV64.inputPoint s))
  access : Retained s.mem t.mem
  outside : ∀ p, ¬(pointRegion (BlsG2Mul.Standard.RISCV64.output s)).Contains p →
    ¬(stackRegion (s.reg 2) 2752).Contains p → t.mem.cells p = s.mem.cells p
  pc : t.pc = s.reg 1#5
  stack : t.reg 2 = s.reg 2
  output : t.reg 20 = s.reg 20
  slot : t.reg 21 = s.reg 21
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4

structure MulRun (c : BlsG2Mul.Standard.RISCV64.Resources base) (e : List (List Access)) (t : CPU) : Prop where
  path : Crypto.RISCV64.Linked.Replay (BlsG2Mul.Standard.RISCV64.linkedAt c.cpu) c.cpu e t
  route : mulRoute c e
  effect : MulEffect c.cpu t

variable {c d : BlsG2Mul.Standard.RISCV64.Resources base} {e f : List (List Access)}

theorem mul_retained (path : Crypto.RISCV64.Linked.Replay (BlsG2Mul.Standard.RISCV64.linkedAt a) s e t) :
    Retained s.mem t.mem := by
  induction path with
  | nil => exact .refl _
  | @step s t r op events fetched grants tail ih =>
    apply Retained.trans _ ih
    cases op with
    | core op => exact ⟨funext (op.permissions s),op.keeps_read s⟩
    | _ => exact .refl _

theorem mul_run (c : BlsG2Mul.Standard.RISCV64.Resources base) :
    ∃ t e, MulRun c e t := by
  obtain ⟨t,e,path,route,h,_,value,frame⟩ := mul_path c
  have keep := BlsG2Mul.Standard.RISCV64.replay_platform _ _ _ path c.placed.loaded
  exact ⟨t,e,path,route,value,mul_retained path,fun p o k => frame p (not_or.mpr ⟨o,k⟩),
    h.pc,h.sp,h.saved 5,h.saved 6,keep _ (.inl rfl),keep _ (.inr rfl)⟩

theorem MulRun.length (h : MulRun c e s) : e.length = BlsG2Mul.Standard.RISCV64.stepsBound :=
  mul_count h.route

theorem mul_pair (c d : BlsG2Mul.Standard.RISCV64.Resources base)
    (same : BlsG2Mul.Standard.RISCV64.Same c.cpu d.cpu) :
    ∃ s t e, e.length = BlsG2Mul.Standard.RISCV64.stepsBound ∧ MulRun c e s ∧ MulRun d e t := by
  obtain ⟨s,e,h⟩ := mul_run c
  obtain ⟨t,f,k⟩ := mul_run d
  have eq := mul_public h.route k.route same
  subst f
  exact ⟨s,t,e,h.length,h,k⟩

#print axioms mul_retained
#print axioms mul_run
#print axioms MulRun.length
#print axioms mul_pair

end Crypto.BlsSign.RISCV64.Stages
