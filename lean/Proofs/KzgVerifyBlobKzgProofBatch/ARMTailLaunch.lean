import Proofs.KzgVerifyBlobKzgProofBatch.ARMTailState

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open LinearStage

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)

theorem beginLoop (h : Continue ctx (l.scratch v) true s)
    (d : Records.Current l v caller s) (_space : Caller.Space l v (frame caller)) (_held : Caller.Borrow ctx.parent l v (frame caller)) :
    Current l v caller (resume true s) ∧ Caller.Progress ctx.parent l v (frame caller) 72 96 s.mem (resume true s).mem ∧
    ((resume true s).readReg64 .x26).toNat = 0 ∧ (resume true s).status = .Running := by
  have b := d.tables.positions
  have ptr : (resume true s).readReg64 .x28 = l.work + 524328#64 := by
    simp (config := {decide := true}) [resume,runDecoded,reset,execInstWithSvc,execAddSubImm,evalAddSub,
      execMoveWide,State.writeReg,State.writeReg64,State.advancePC,State.readReg,State.readReg64,RegFile.read,
      RegFile.write,addWithCarry64_add,BitVec.add_assoc]
    have raw := b.scratch
    simp [State.readReg64,RegFile.read] at raw
    rw [raw,BitVec.add_assoc]
    rfl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,ptr,?_⟩,?_,rfl,(effect true s).2.2.1.trans h.live⟩
  · exact (effect true s).2.1.trans d.stack
  · exact b.cfg
  · exact b.scratch
  · exact b.out
  · exact b.count
  · exact b.cg
  · exact ⟨d.tables.columns.zs,d.tables.columns.ys,d.tables.columns.powers,d.tables.columns.products,
      d.tables.columns.differences,d.tables.columns.message,d.tables.columns.msm⟩
  · rw [(effect true s).2.2.2]
    exact Caller.Progress.refl _ _ _ _ _ _ _

theorem start {tr : Weighting.Trace} (h : Weighting.Run ctx rom v (l.scratch v) a s tr u)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Position ctx l v caller 0 u ∧ Caller.Progress ctx.parent l v (frame caller) 72 96 s.mem u.mem := by
  have pc := (h.result valid.ready).2.1
  cases h with
  | mk seed first products second =>
    have m := Weighting.beforeSecond seed first products d valid space held
    have c := d.advance m space held
    cases second with
    | mk run next =>
      have b := run.movement c valid space held
      obtain ⟨current,progress,index,live⟩ := beginLoop next (c.advance b space held) space held
      exact ⟨⟨current,pc,index,live⟩,(m.trans b).progress.trans progress⟩

#print axioms beginLoop
#print axioms start
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Tail
