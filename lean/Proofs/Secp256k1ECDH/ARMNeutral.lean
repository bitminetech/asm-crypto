import Proofs.Secp256k1ECDH.ARMLinked
import Proofs.Poly1305.ARM64Local
import Models.ARM64CallFrame

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (localInstruction)

open Crypto.Poly1305 (Word)
abbrev FramedCPU := Crypto.ARM64.CallFrame.State

def framedStep (op : Arm64.Instr) (s next : FramedCPU) : Prop :=
  next = ⟨execute op s.cpu, s.fpcr⟩

def framedAmbient {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (s : FramedCPU) : FramedCPU :=
  ⟨env.advance tick s.cpu, s.fpcr⟩

def scalarFPCRNeutral (op : Arm64.Instr) : Bool :=
  localInstruction op || match op with
  | .bl .. | .tbz .. | .dataProc2 .W64 .LSRV .. => true
  | _ => false

def neutralFPCR (op : Arm64.Instr) : Bool :=
  scalarFPCRNeutral op || decide (op = .nop)

/-- Scan each aligned word once, with the same byte order and incomplete-word
    behavior as the imported fetch. -/
def neutralBytes : List (BitVec 8) → Bool
  | b0 :: b1 :: b2 :: b3 :: tail =>
    (Arm64.decode (b3 ++ b2 ++ b1 ++ b0)).all neutralFPCR && neutralBytes tail
  | _ => true

def allNeutralFPCR (program : Arm64.Program) : Bool := neutralBytes program.code

private theorem aligned_tail (n : Nat) (bs : List (BitVec 8)) (h : neutralBytes bs = true) :
    neutralBytes (bs.drop (4 * n)) = true := by
  induction n generalizing bs with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,← List.drop_drop]
    apply ih
    match bs with
    | _ :: _ :: _ :: _ :: rest =>
      rw [neutralBytes,Bool.and_eq_true] at h
      exact h.2
    | [] | [_] | [_,_] | [_,_,_] => rfl

theorem neutral_of_fetch {program : Arm64.Program} {pc : Word} {op : Arm64.Instr}
    (allNeutral : allNeutralFPCR program = true) (fetched : program.fetch pc = some op) :
    neutralFPCR op = true := by
  unfold Arm64.Program.fetch at fetched
  split at fetched
  next => contradiction
  next =>
    unfold Arm64.Program.readWordOff at fetched
    split at fetched
    next => contradiction
    next aligned =>
      have h := aligned_tail ((pc - program.base).toNat / 4) program.code allNeutral
      rw [show 4 * ((pc - program.base).toNat / 4) = (pc - program.base).toNat by omega] at h
      split at fetched
      next a b c d rest eq =>
        rw [eq,neutralBytes,Bool.and_eq_true] at h
        have first := h.1
        simp only [Option.bind_some] at fetched
        rw [fetched] at first
        exact first
      next => contradiction

set_option maxRecDepth 38000
set_option maxHeartbeats 12000000

theorem neutralEntry : allNeutralFPCR (imagesAt 0 (.main)) = true := by decide +kernel
theorem neutralLoader : allNeutralFPCR (imagesAt 0 (.lift .wrapper)) = true := by decide +kernel
theorem neutralMultiply : allNeutralFPCR (imagesAt 0 (.multiply .main)) = true := by decide +kernel
theorem neutralAddition : allNeutralFPCR (imagesAt 0 (.multiply (.add .parent))) = true := by decide +kernel
theorem neutralDoubling : allNeutralFPCR (imagesAt 0 (.multiply (.double .parent))) = true := by decide +kernel
theorem neutralAffine : allNeutralFPCR (imagesAt 0 (.affine .wrapper)) = true := by decide +kernel
theorem neutralExponent : allNeutralFPCR (imagesAt 0 (.affine (.leaf .exponentiate))) = true := by decide +kernel
theorem neutralFieldMul : allNeutralFPCR (imagesAt 0 (.lift (.field .mul))) = true := by decide +kernel
theorem neutralFieldAdd : allNeutralFPCR (imagesAt 0 (.lift (.field .add))) = true := by decide +kernel
theorem neutralFieldSub : allNeutralFPCR (imagesAt 0 (.lift (.field .sub))) = true := by decide +kernel

end Crypto.Secp256k1.ECDH.ARM64
