import Proofs.Secp256k1ModSub.RISCVAccess
import Proofs.Secp256k1PointDouble.RISCVAbi
import Proofs.P256PointLoad.RISCVPublic

namespace Crypto.Secp256k1.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (observations publicPath public_path PublicFlow)
open Crypto.P256.PointLoad.RISCV64 (observations_core)
open Crypto.P256.ModAdd (Words)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

structure PublicFrame (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  output : s.reg 9 = t.reg 9
  pool : s.reg 27 = t.reg 27
  coefficient : s.reg 26 = t.reg 26

private theorem argument_public {s t : CPU} (same : PublicFrame s t) (slot : Slot) :
    argumentAddress s slot = argumentAddress t slot := by
  simp only [argumentAddress, same.stack, same.coefficient]

private theorem entered_public {base : Addr} {i : CallIndex} {s t : CPU}
    (same : PublicFrame s t) (a : Entered base i s (entered i s)) (b : Entered base i t (entered i t)) :
    Crypto.Ed25519.ScalarAdd.RISCV64.SameAddresses (entered i s) (entered i t) :=
  ⟨a.pc.trans b.pc.symm,
    a.lhs.trans ((argument_public same _).trans b.lhs.symm),
    a.rhs.trans ((argument_public same _).trans b.rhs.symm),
    a.modulus.trans (same.pool.trans b.modulus.symm),
    a.output.trans ((argument_public same _).trans b.output.symm),
    a.link.trans b.link.symm, a.stack.trans (same.stack.trans b.stack.symm)⟩

theorem field_public (op : Crypto.P256.PointLoad.ARM64.FieldOp) {s t : CPU} (same : Crypto.Ed25519.ScalarAdd.RISCV64.SameAddresses s t) :
    Crypto.AES128CTR.RISCV64.observations (fieldCode op) s = Crypto.AES128CTR.RISCV64.observations (fieldCode op) t := by
  cases op
  · have common : PublicFlow Crypto.P256.ModMul.RISCV64.initialRegisters s t := by
      refine ⟨same.pc, ?_⟩
      intro r held
      simp only [Crypto.P256.ModMul.RISCV64.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at held
      rcases held with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [same.link, same.stack, same.left, same.right, same.modulus, same.result]
    simpa only [fieldCode, observations_core] using Crypto.Ed25519.ScalarMul.RISCV64.public_trace common
  · exact Crypto.Ed25519.ScalarAdd.RISCV64.public_trace same
  · exact Crypto.Secp256k1.ModSub.RISCV64.public_trace same

def callTrace (i : CallIndex) (s : CPU) : List (List Access) :=
  observations (arguments (operation i) ++ [jump i]) s ++
    Crypto.AES128CTR.RISCV64.observations (fieldCode (operation i).kind) (entered i s)

theorem call_trace_public {base : Addr} {i : CallIndex} {s t : CPU}
    (same : PublicFrame s t) (a : Entered base i s (entered i s)) (b : Entered base i t (entered i t)) :
    callTrace i s = callTrace i t := by
  let publicRegs : List Reg := [0, 2, 9, 26, 27]
  have initial : PublicFlow publicRegs s t := by
    refine ⟨same.pc, ?_⟩
    intro r member
    simp only [publicRegs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    exacts [(Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm,
      same.stack, same.output, same.coefficient, same.pool]
  have accepted : ∀ j : CallIndex, (publicPath (arguments (operation j) ++ [jump j]) [0, 2, 9, 26, 27]).isSome = true :=
    by decide +kernel
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp (accepted i)
  have parent := (public_path checked initial).1
  exact congrArg₂ List.append parent (field_public _ (entered_public same a b))

def arithmeticTrace : List CallIndex → CPU → List (List Access)
  | [], _ => []
  | i :: rest, s => callTrace i s ++ arithmeticTrace rest (performed i s)

private theorem same_after {base : Addr} {i : CallIndex} {s t : CPU} {x y : Words}
    (same : PublicFrame s t) (a : Entered base i s (entered i s)) (b : Entered base i t (entered i t))
    (left : FieldEffect (operation i).kind (entered i s) (performed i s) x)
    (right : FieldEffect (operation i).kind (entered i t) (performed i t) y) :
    PublicFrame (performed i s) (performed i t) :=
  ⟨left.pc.trans (a.link.trans (right.pc.trans b.link).symm),
    left.stack.trans (a.stack.trans (same.stack.trans (right.stack.trans b.stack).symm)),
    left.output.trans (a.parentOutput.trans (same.output.trans (right.output.trans b.parentOutput).symm)),
    left.pool.trans (a.parentModulus.trans (same.pool.trans (right.pool.trans b.parentModulus).symm)),
    (keeps_coefficient _ _).trans (a.parentCoefficient.trans
      (same.coefficient.trans ((keeps_coefficient _ _).trans b.parentCoefficient).symm))⟩

theorem arithmetic_trace_public {base : Addr} {indices : List CallIndex} {s t outS outT : CPU}
    (same : PublicFrame s t) (a : CallSequence base indices s outS) (b : CallSequence base indices t outT) :
    arithmeticTrace indices s = arithmeticTrace indices t := by
  induction a generalizing t outT with
  | nil => rfl
  | cons entry _ _ _ _ _ left _ _ ih =>
    cases b with
    | cons entry' _ _ _ _ _ right _ rest =>
      exact congrArg₂ List.append (call_trace_public same entry entry')
        (ih (same_after same entry entry' left right) rest)

theorem arithmetic_replay_trace {base : Addr} {indices : List CallIndex} {s t : CPU}
    (path : CallSequence base indices s t) : Native base s (arithmeticTrace indices s) t := by
  induction path with
  | nil => exact .nil _
  | @cons i _ _ _ _ _ _ _ _ _ _ parent leaf _ leafObservation _ ih =>
    have head := parent.observations_eq
    unfold arithmeticTrace callTrace
    rw [← head, ← leafObservation, List.append_assoc]
    exact (parent_linked parent).append ((Native.segment (base := base) (r := .field (operation i).kind) leaf).append ih)

end Crypto.Secp256k1.PointDouble.RISCV64
