import Proofs.Secp256k1Sign.ARMScalarEntry
import Proofs.Secp256k1Sign.ScalarField

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)

set_option maxRecDepth 23000
set_option maxHeartbeats 2400000
attribute [local irreducible] scalarEntry scalarSetup

def scalarPC (n : Nat) := if h : n < 9 then argsOffset ⟨n,h⟩ else 0x490

theorem scalar_offsets : ∀ j : Fin 9, scalarPC j.val = argsOffset j ∧
    site (scalarSite16 j) + 4 = scalarPC (j.val + 1) := by decide +kernel

def secondPtr (base sp : BitVec 64) (op : Scalar) :=
  match op.right with
  | some b => b.address sp
  | none => base + 0x19c0#64

structure AtScalar (os : SignImage.ARM64.System) (base sp pool : BitVec 64) (j : Fin 9) (u : State) : Prop where
  pc : u.pc = base + destination os (operation (scalarSite j))
  stack : u.sp = sp
  lhs : u.readReg64 .x0 = (scalarAt j).left.address sp
  rhs : u.readReg64 .x1 = secondPtr base sp (scalarAt j)
  modulus : u.readReg64 .x2 = pool
  output : u.readReg64 .x3 = (scalarAt j).dst.address sp
  live : u.status = .Running
  link : u.readReg64 .lr = base + BitVec.ofNat 64 (scalarPC (j.val+1))

variable {os base j s}

theorem ScalarAccess.positions (h : ScalarAccess os base j s) :
    AtScalar os base (s.sp) (s.readReg64 .x26) j (scalarEntry os j s) := by
  have call := h.called
  have prep := h.setup
  constructor
  · rw [call.target,(scalar_layout j).2.2.1]
  · exact call.stack.trans prep.stack
  · exact (call.saved 0 (by decide)).trans prep.lhs
  · refine (call.saved 1 (by decide)).trans (prep.rhs.trans ?_)
    unfold secondPtr
    cases eq : (scalarAt j).right with
    | some b => rfl
    | none =>
      change s.pc + 0x156c#64 = _
      rw [h.pc,BitVec.add_assoc]
      exact congrArg (fun n => base + n)
        ((BitVec.ofNat_add (argsOffset j) 0x156c).symm.trans
          (congrArg (BitVec.ofNat 64) ((args_bytes os j).2.2 eq)))
  · exact (call.saved 2 (by decide)).trans prep.modulus
  · exact (call.saved 3 (by decide)).trans prep.output
  · exact call.live.trans (prep.live.trans h.live)
  · rw [call.link,← (scalar_offsets j).2,BitVec.ofNat_add,BitVec.add_assoc]

theorem ScalarAccess.stable (h : ScalarAccess os base j s) :
    Stable s.mem (scalarEntry os j s).mem (s.sp) 928 := by
  rw [h.called.memory,h.setup.memory]
  exact Stable.refl _ _ _

theorem ScalarAccess.values {v} (h : ScalarAccess os base j s)
    (state : ScalarState s.mem (s.sp) j.val v) :
    ScalarState (scalarEntry os j s).mem (s.sp) j.val v := by
  rw [h.called.memory,h.setup.memory]
  exact state

end Crypto.Secp256k1.Sign.ARM64
