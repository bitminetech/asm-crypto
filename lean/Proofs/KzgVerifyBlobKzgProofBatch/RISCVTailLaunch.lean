import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTailState

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open LinearStage

open Crypto.Poly1305.RISCV64 (Op execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.RISCV64 (Instruction)

theorem beginLoop (_h : Continue ctx (l.scratch v) true s)
    (d : Records.Current l v caller s) (_space : Caller.Space l v (frame caller)) (_held : Caller.Borrow ctx.parent l v (frame caller)) :
    Current l v caller (resume true s) ∧ Caller.Progress ctx.parent l v (frame caller) 40 112 s.mem (resume true s).mem ∧
    ((resume true s).reg 24).toNat = 0 := by
  have b := d.tables.positions
  have ptr : (resume true s).reg 18 = l.work + 524328#64 := by
    simp (config := {decide := true}) [resume,execute,reset,li,ins,lift,add,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      CPU.put,CPU.reg,CPU.advance]
    have raw := b.scratch
    simp (config := {decide := true}) [CPU.reg] at raw
    rw [raw,BitVec.add_assoc]
    rfl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,ptr,?_⟩,?_,?_⟩
  · exact (effect true s).2.1.trans d.stack
  · simpa (config := {decide := true}) [resume,execute,reset,li,ins,lift,add,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      CPU.put,CPU.reg,CPU.advance] using b.cfg
  · simpa (config := {decide := true}) [resume,execute,reset,li,ins,lift,add,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      CPU.put,CPU.reg,CPU.advance] using b.scratch
  · simpa (config := {decide := true}) [resume,execute,reset,li,ins,lift,add,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      CPU.put,CPU.reg,CPU.advance] using b.out
  · simpa (config := {decide := true}) [resume,execute,reset,li,ins,lift,add,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      CPU.put,CPU.reg,CPU.advance] using b.count
  · simpa (config := {decide := true}) [resume,execute,reset,li,ins,lift,add,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      CPU.put,CPU.reg,CPU.advance] using b.cg
  · constructor
    · simpa (config := {decide := true}) [resume,execute,reset,li,ins,lift,add,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      CPU.put,CPU.reg,CPU.advance] using d.tables.columns.zs
    · simpa (config := {decide := true}) [resume,execute,reset,li,ins,lift,add,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      CPU.put,CPU.reg,CPU.advance] using d.tables.columns.ys
    all_goals rw [(effect true s).2.1,(effect true s).2.2]
    · exact d.tables.columns.powers
    · exact d.tables.columns.products
    · exact d.tables.columns.differences
    · exact d.tables.columns.message
    · exact d.tables.columns.msm
  · rw [(effect true s).2.2]
    exact Caller.Progress.refl _ _ _ _ _ _ _
  · simp (config := {decide := true}) [resume,execute,reset,li,ins,lift,add,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      CPU.put,CPU.reg,CPU.advance]

theorem start {tr : Weighting.Trace} (h : Weighting.Run ctx rom v (l.scratch v) a s tr u)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Position ctx l v caller 0 u ∧ Caller.Progress ctx.parent l v (frame caller) 40 112 s.mem u.mem := by
  have pc := (h.result valid.ready).2.1
  cases h with
  | mk seed first products second =>
    have m := Weighting.beforeSecond seed first products d valid space held
    have c := d.advance m space held
    cases second with
    | mk run next =>
      have b := run.movement c valid space held
      obtain ⟨current,progress,index⟩ := beginLoop next (c.advance b space held) space held
      exact ⟨⟨current,pc,index⟩,(m.trans b).progress.trans progress⟩

#print axioms beginLoop
#print axioms start
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Tail
