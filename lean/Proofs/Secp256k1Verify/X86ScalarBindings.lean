import Proofs.Secp256k1Verify.X86ScalarEntry
import Proofs.Secp256k1Verify.ScalarField

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)

set_option maxRecDepth 23000
set_option maxHeartbeats 2400000
attribute [local irreducible] scalarEntry scalarSetup

def scalarPC (n : Nat) := if h : n < 8 then argsOffset ⟨n,h⟩ else 0x376

theorem scalar_offsets : ∀ j : Fin 8, scalarPC j.val = argsOffset j ∧
    site (scalarSite j) + 5 = scalarPC (j.val + 1) := by decide +kernel

def secondPtr (base sp : BitVec 64) (op : Scalar) :=
  match op.right with
  | some b => b.address sp
  | none => base + 0x1958#64

structure AtScalar (base sp pool : BitVec 64) (j : Fin 8) (u : Cpu) : Prop where
  pc : u.rip = base + destination (operation (scalarSite j))
  stack : u.regs.get .rsp = sp - 8#64
  lhs : u.regs.get .rdi = (scalarAt j).left.address sp
  rhs : u.regs.get .rsi = secondPtr base sp (scalarAt j)
  modulus : u.regs.get .rdx = pool
  output : u.regs.get .rcx = (scalarAt j).dst.address sp
  live : u.ms = none
  link : u.mem.readSize .q (u.regs.get .rsp) = base + BitVec.ofNat 64 (scalarPC (j.val+1))

variable {base a j s}

theorem ScalarAccess.positions (h : ScalarAccess base a j s) :
    AtScalar base (s.regs.get .rsp) (s.regs.get .r15) j (scalarEntry j s) := by
  have call := h.called
  have prep := h.setup
  constructor
  · exact call.target
  · rw [call.stack,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  · exact (call.saved .rdi (by decide)).trans prep.lhs
  · refine (call.saved .rsi (by decide)).trans (prep.rhs.trans ?_)
    unfold secondPtr
    cases eq : (scalarAt j).right with
    | some b => rfl
    | none =>
      change s.rip + 0x16c1#64 = _
      rw [h.pc,BitVec.add_assoc]
      exact congrArg (fun n => base + n)
        ((BitVec.ofNat_add (argsOffset j) 0x16c1).symm.trans
          (congrArg (BitVec.ofNat 64) ((args_bytes j).2.2 eq)))
  · exact (call.saved .rdx (by decide)).trans prep.modulus
  · exact (call.saved .rcx (by decide)).trans prep.output
  · exact call.live
  · rw [call.link,← (scalar_offsets j).2,BitVec.ofNat_add,BitVec.add_assoc]

theorem ScalarAccess.stable (h : ScalarAccess base a j s) (w : Space (s.regs.get .rsp) 920) :
    Stable (byteView s.mem) (byteView (scalarEntry j s).mem) (s.regs.get .rsp) 920 := by
  rw [h.called.memory,h.setup.memory,h.setup.saved .rsp (by decide) (by decide) (by decide) (by decide),byteView_write64]
  exact Stable.push w (by decide) _

theorem ScalarAccess.values {v} (h : ScalarAccess base a j s)
    (state : ScalarState (byteView s.mem) (s.regs.get .rsp) j.val v) :
    ScalarState (byteView (scalarEntry j s).mem) (s.regs.get .rsp) j.val v := by
  rw [h.called.memory,h.setup.memory,h.setup.saved .rsp (by decide) (by decide) (by decide) (by decide),byteView_write64]
  refine ⟨?_,state.canonical⟩
  intro c
  rw [← state.read c]
  apply congrArg Crypto.P256.ModAdd.Words.value
  apply Sign.same_limbs
  intro k
  have := k.isLt
  have fit := c.layout.2.1
  unfold Cell.address
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (by bv_omega)

end Crypto.Secp256k1.Verify.X86_64
