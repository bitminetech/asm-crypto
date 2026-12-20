import Proofs.KzgVerifyBlobKzgProofBatch.X86DigestEntry

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : Cpu}
open Crypto.X86_64 (DataByte)
open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
variable {a : Batch} {log : NativeHash.Log} {body : Reduction.Log}

open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)

theorem randomFixed (ctx : Context) (y : Bool) (s : Cpu) (live : s.ms = none) :
    Fixed s (RandomArgs.launch y ctx.adx ctx.profile ctx.base s) := by
  cases y <;> simp only [RandomArgs.launch,Calls.entered,execute,RandomArgs.ops,List.foldl_cons,
    List.foldl_nil,Bool.false_eq_true,if_false,if_true]
  all_goals simp (disch := first | exact live | decide) only [load_word_effect,lea_word_effect]
  all_goals constructor <;> simp (config := {decide := true}) [Regs.get_set_ne]

theorem hashFixed {h : HashStage.Site ctx (l.scratch v) v.blobs.size a s} (done : HashStage.Complete (v := v) h xs log t) :
    Fixed s t := by
  apply (randomFixed ctx false s h.start.live).trans
  change Fixed (HashStage.entry ctx s) t
  cases done.hash with
  | scalar _ ran => exact (Preserves.saved ran.result.saved).baseRegs
  | hardware _ ran =>
    constructor <;> apply ran.result.saved <;> unfold Crypto.X86_64.SHA.ShouldPreserve <;> decide

theorem reductionFixed {base : Address} {g : Reduction.Grant base s}
    (ran : Reduction.Run g body t) : Fixed s t ∧ t.ms = none := by
  obtain ⟨run,rfl⟩ := ran
  rcases g with ⟨child,rfl⟩
  exact ⟨(Preserves.saved run.result.saved).baseRegs,run.result.live⟩

theorem reducedFixed {h : Reduction.Site ctx (l.scratch v) v.blobs.size s} (done : Reduction.Complete v a h xs body t) :
    Fixed s t ∧ t.ms = none := by
  have front := randomFixed ctx true s h.start.live
  have back := reductionFixed done.run
  exact ⟨front.trans back.1,back.2⟩

#print axioms randomFixed
#print axioms hashFixed
#print axioms reductionFixed
#print axioms reducedFixed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
