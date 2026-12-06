import Proofs.Ed25519PublicKey.RISCV64PointLoopControl
import Proofs.Ed25519PublicKey.RISCV64PointTransfer
import Proofs.Ed25519PublicKey.RISCV64PointSnapshot
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk callerLeave)
open Crypto.SHA512Block.RISCV64 (scalar wordOffset)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)

def pointOutputPair (i : Nat) : List Op :=
  [scalar (.load .double 5 2 (wordOffset i)) 2, scalar (.store .double 5 8 (wordOffset i)) 4]

def pointOutputCode : Nat → List Op
  | 0 => []
  | n + 1 => pointOutputCode n ++ pointOutputPair n

def pointOutputImage := (pointMulInstructions.drop 95).take 32
def pointMulReturnImage := pointMulInstructions.drop 127
def pointMulReturnCode := callerLeave 384

theorem pointOutput_decodes : pointOutputImage.mapM decodeChunk = some (pointOutputCode 16) ∧
    pointMulReturnImage.mapM decodeChunk = some pointMulReturnCode := by decide +kernel

private theorem outputPair_effect (s : CPU) (i : Nat) :
    let out := execute (pointOutputPair i) s
    out.mem = s.mem.write64 (s.reg 8#5 + wordOffset i) (snapshotWord s 2#5 i) ∧
      out.pc = s.pc + 6#64 ∧ (∀ r, r ≠ 5#5 → out.reg r = s.reg r) := by
  let fetched := (s.advance 2).put 5#5 (snapshotWord s 2#5 i)
  have load : (scalar (.load .double 5 2 (wordOffset i)) 2).step s = fetched := rfl
  have store : (scalar (.store .double 5 8 (wordOffset i)) 4).step fetched =
      (fetched.advance 4).write (s.mem.write64 (s.reg 8#5 + wordOffset i) (snapshotWord s 2#5 i)) := by
    change (fetched.advance 4).write (fetched.mem.write64 (fetched.reg 8#5 + wordOffset i) (fetched.reg 5#5)) = _
    simp (config := {decide := true}) [fetched]
  dsimp only
  simp only [pointOutputPair, execute, List.foldl_cons, List.foldl_nil, load, store]
  refine ⟨rfl, by simp [fetched, BitVec.add_assoc], ?_⟩
  intro r reg
  rw [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, if_neg reg,
    Crypto.RISCV64.reg_advance]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

structure PointOutputDisjoint (s : CPU) : Prop where
  source : ∀ (i : Fin 16) (j : Fin 8),
    128 ≤ (s.reg 2#5 + wordOffset i.val + BitVec.ofNat 64 j.val - s.reg 8#5).toNat

structure PointOutputView (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = writeWords s.mem (s.reg 8#5) (snapshotWord s 2#5) n
  pc : out.pc = s.pc + BitVec.ofNat 64 (6 * n)
  reg : ∀ r, r ≠ 5#5 → out.reg r = s.reg r

set_option maxRecDepth 8192 in
theorem pointOutput_effect (s : CPU) (access : PointOutputDisjoint s) (n : Nat) (bound : n ≤ 16) :
    PointOutputView s (execute (pointOutputCode n) s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [pointOutputCode, execute], fun _ _ => rfl⟩
  | succ n ih =>
    let mid := execute (pointOutputCode n) s
    have prev := ih (by omega)
    have step := outputPair_effect mid n
    have keepStack : mid.reg 2#5 = s.reg 2#5 := prev.reg _ (by decide)
    have keepOutput : mid.reg 8#5 = s.reg 8#5 := prev.reg _ (by decide)
    have limb : snapshotWord mid 2#5 n = snapshotWord s 2#5 n := by
      rw [snapshotWord, snapshotWord, keepStack]
      apply read64_eq_of_cells
      intro j
      rw [show mid.mem = _ from prev.memory]
      apply writeWords_outside
      exact (show 8 * n ≤ 128 by omega).trans (access.source ⟨n, by omega⟩ j)
    rw [pointOutputCode, execute_append]
    refine ⟨?_, ?_, fun r h => (step.2.2 r h).trans (prev.reg r h)⟩
    · rw [step.1, keepOutput, limb, show mid.mem = _ from prev.memory]
      rfl
    · rw [step.2.1, show mid.pc = _ from prev.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

theorem pointOutput_reference (s : CPU) (access : PointOutputDisjoint s) :
    pointAt (execute (pointOutputCode 16) s) (s.reg 8#5) = pointAt s (s.reg 2#5) := by
  apply pointAt_words
  intro i
  rw [(pointOutput_effect s access 16 (by decide)).memory]
  exact writeWords_word _ _ _ 16 i.val i.isLt (by decide)

end Crypto.Ed25519.PublicKey.RISCV64
