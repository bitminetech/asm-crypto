import Proofs.BlsPsi.RISCVThroughMask

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access reg_put reg_advance pc_advance pc_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded run_append observations)
open Crypto.BlsPsi2.RISCVScalar (addImmediate step_addi)
open Crypto.BlsPsi2.RISCV64 (moveReg move_effect)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_grants sizedPhaseChecked)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)

def affineArgs : List Op := [moveReg 10 18,moveReg 11 2]

def Child.args : Child → List Op
  | .affine => affineArgs
  | .negX => [addImmediate 10 2 48 2,addImmediate 11 2 240 2]
  | .mulX => [moveReg 10 19,addImmediate 11 2 192 2,moveReg 12 2]
  | .negY => [addImmediate 10 2 144 2,addImmediate 11 2 240 2]
  | .mulY => [addImmediate 10 19 96 4,addImmediate 11 2 192 2,addImmediate 12 2 96 2]

def Child.preparation : Child → Nat
  | .affine => 64
  | .negX => 106
  | .mulX => 114
  | .negY => 152
  | .mulY => 160

def Child.ready (c : Child) (s : CPU) := runDecoded c.args s
def Child.entered (c : Child) (s : CPU) := c.call.step (c.ready s)

theorem child_setup_checked (c : Child) :
    checkFragment riscvInstructions c.preparation (c.args ++ [c.call]) = true := by
  cases c <;> decide +kernel

theorem child_setup_replay {base : Addr} {s : CPU} (c : Child)
    (pc : s.pc = base+BitVec.ofNat 64 c.preparation)
    (code : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations (c.args ++ [c.call]) s) (c.entered s) := by
  have noMemory : sizedPhaseChecked 400 [] [] (c.args ++ [c.call]) = true := by cases c <;> decide +kernel
  have path := fragment_replay (child_setup_checked c) pc code grants (sized_phase_grants ⟨by simp,by simp⟩ noMemory)
  change Replay riscvInstructions base s _ (runDecoded (c.args ++ [c.call]) s) at path
  rw [run_append] at path
  exact path

structure AffineArguments (s t : CPU) : Prop where
  pc : t.pc = s.pc+4#64
  input : t.reg 10 = s.reg 18
  output : t.reg 11 = s.reg 2
  stack : t.reg 2 = s.reg 2
  mem : t.mem = s.mem
  points : t.reg 9 = s.reg 9 ∧ t.reg 18 = s.reg 18
  mask : t.reg 20 = s.reg 20

theorem affine_arguments (s : CPU) : AffineArguments s (Child.affine.ready s) := by
  constructor <;>
    simp (config := {decide := true}) only [Child.ready, Child.args, affineArgs,runDecoded,List.foldl_cons,List.foldl_nil,
      move_effect,reg_put,reg_advance,pc_put,pc_advance,memory_advance,if_pos,if_neg,BitVec.add_assoc] <;> rfl

def affineCPU (s : CPU) := Child.affine.entered (maskedCPU s)
def affineTrace (s : CPU) : List (List Access) :=
  headMaskTrace s ++ observations (Child.affine.args ++ [Child.affine.call]) (maskedCPU s)

set_option maxRecDepth 16000 in
theorem through_affine_setup {base : Addr} (c : Invocation base) :
    Replay riscvInstructions base c.cpu (affineTrace c.cpu) (affineCPU c.cpu) := by
  have prefixRun := through_mask c
  have after := (Context.initial c).advance prefixRun
  have effect := masked_entry c.cpu
  have call := child_setup_replay .affine (effect.pc.trans (congrArg (· + 64#64) c.pc))
    (after.mapped.loaded .wrapper) (after.mapped.grants .wrapper)
  exact append_replay prefixRun call

end Crypto.BlsPsi.RISCV64
