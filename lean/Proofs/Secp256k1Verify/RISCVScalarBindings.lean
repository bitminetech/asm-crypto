import Proofs.Secp256k1Verify.RISCVScalarEntry
import Proofs.Secp256k1Verify.ScalarField

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 23000
set_option maxHeartbeats 2400000
attribute [local irreducible] scalarEntry scalarSetup

def scalarPC (n : Nat) := if h : n < 8 then argsOffset ⟨n,h⟩ else 0x62c

theorem scalar_offsets : ∀ j : Fin 8, scalarPC j.val = argsOffset j ∧
    site (scalarSite j) + 4 = scalarPC (j.val + 1) := by decide +kernel

def secondPtr (base sp : BitVec 64) (op : Scalar) :=
  match op.right with
  | some b => b.address sp
  | none => base + 0x1948#64

structure AtScalar (base sp pool : BitVec 64) (j : Fin 8) (u : CPU) : Prop where
  pc : u.pc = base + destination (operation (scalarSite j))
  stack : u.reg 2 = sp
  lhs : u.reg 10 = (scalarAt j).left.address sp
  rhs : u.reg 11 = secondPtr base sp (scalarAt j)
  modulus : u.reg 12 = pool
  output : u.reg 13 = (scalarAt j).dst.address sp
  link : u.reg 1 = base + BitVec.ofNat 64 (scalarPC (j.val+1))

variable {base j s}

theorem ScalarAccess.positions (h : ScalarAccess base j s) :
    AtScalar base (s.reg 2) (s.reg 25) j (scalarEntry j s) := by
  have call := h.called
  have prep := h.setup
  constructor
  · exact call.target
  · exact (call.saved 2 (by decide)).trans (prep.saved 2 (by decide))
  · exact (call.saved 10 (by decide)).trans prep.lhs
  · refine (call.saved 11 (by decide)).trans (prep.rhs.trans ?_)
    unfold secondPtr
    cases eq : (scalarAt j).right with
    | some b => rfl
    | none =>
      change s.pc + 0x1376#64 = _
      rw [h.pc,BitVec.add_assoc]
      exact congrArg (fun n => base + n)
        ((BitVec.ofNat_add (argsOffset j) 0x1376).symm.trans
          (congrArg (BitVec.ofNat 64) ((args_bytes j).2.2 eq)))
  · exact (call.saved 12 (by decide)).trans prep.modulus
  · exact (call.saved 13 (by decide)).trans prep.output
  · rw [call.link,← (scalar_offsets j).2,BitVec.ofNat_add,BitVec.add_assoc]

theorem ScalarAccess.stable (h : ScalarAccess base j s) :
    Stable s.mem (scalarEntry j s).mem (s.reg 2) 992 := by
  rw [h.called.memory,h.setup.memory]
  exact Stable.refl _ _ _

theorem ScalarAccess.values {v} (h : ScalarAccess base j s)
    (state : ScalarState s.mem (s.reg 2) j.val v) :
    ScalarState (scalarEntry j s).mem (s.reg 2) j.val v := by
  rw [h.called.memory,h.setup.memory]
  exact state

end Crypto.Secp256k1.Verify.RISCV64
