import Proofs.Secp256k1Sign.ScalarLayout
import Proofs.Secp256k1Sign.X86Calls
import Proofs.Secp256k1PointAffine.X86Arguments

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes)
open Crypto.P256.PointLoad.X86_64 (addressArgument moveArgument)
open Crypto.Secp256k1.PointAffine.X86_64 (withArgument move_state address_state)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

def args (op : Scalar) : List Instr :=
  [addressArgument .rdi .rsp (BitVec.ofNat 64 op.left.offset) 8,
   (match op.right with
    | some b => addressArgument .rsi .rsp (BitVec.ofNat 64 b.offset) 8
    | none => ⟨.lea .q .rsi {ripRel := true, disp := 0x1b93#64}, 7⟩),
   moveArgument .rdx .r15,addressArgument .rcx .rsp (BitVec.ofNat 64 op.dst.offset) 8]

def argsWidth (op : Scalar) : Nat := if op.right.isSome then 27 else 26

def argsOffset (j : Fin 9) : Nat := site (scalarSite16 j) - argsWidth (scalarAt j)

def argsFirst (j : Fin 9) : Nat := 293 + 5 * j.val

theorem args_bytes (os) : ∀ j : Fin 9,
    span os (argsFirst j) (args (scalarAt j)).length = args (scalarAt j) ∧
    argsOffset j + argsWidth (scalarAt j) = site (scalarSite16 j) ∧
    ((scalarAt j).right = none → argsOffset j + 0x1ba2 = 0x2268) := by
  cases os <;> decide +kernel

structure ScalarPrepared (op : Scalar) (s t : Cpu) : Prop where
  lhs : t.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 op.left.offset
  rhs : t.regs.get .rsi = match op.right with
    | some b => s.regs.get .rsp + BitVec.ofNat 64 b.offset
    | none => s.rip + 0x1ba2#64
  modulus : t.regs.get .rdx = s.regs.get .r15
  output : t.regs.get .rcx = s.regs.get .rsp + BitVec.ofNat 64 op.dst.offset
  pc : t.rip = s.rip + BitVec.ofNat 64 (argsWidth op)
  memory : t.mem = s.mem
  live : t.ms = none
  saved : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r

private theorem exponent_effect (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.lea .q .rsi {ripRel := true, disp := 0x1b93#64}, 7⟩ s =
      withArgument s .rsi (s.rip + 0x1b9a#64) 7 := by
  simp [withArgument,X86.step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Ea.offset,
    Value.writeView,BitVec.add_assoc]

theorem args_effect (op : Scalar) (s : Cpu) (live : s.ms = none) :
    ScalarPrepared op s (runOps (args op) s) := by
  rcases op with ⟨left,_ | b,dst⟩ <;> constructor
  all_goals try
    intro r a b c d
    have h0 := Ne.symm a
    have h1 := Ne.symm b
    have h2 := Ne.symm c
    have h3 := Ne.symm d
  all_goals simp (config := {decide := true}) [args,argsWidth,runOps,exponent_effect,move_state,address_state,withArgument,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc, *]

end Crypto.Secp256k1.Sign.X86_64
