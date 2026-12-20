import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDigestEntry

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : CPU}
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)
variable {a : Batch} {log : NativeHash.Log} {body : Reduction.Log}

open Crypto.RISCV64 (Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (Op execute)

theorem randomFixed (ctx : Context) (y : Bool) (s : CPU) :
    Fixed s (RandomArgs.launch y ctx.profile ctx.base s) := by
  cases y <;> constructor <;> simp (config := {decide := true}) [RandomArgs.launch,Calls.entered,execute,RandomArgs.ops,
    mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg]

theorem hashFixed {h : HashStage.Site ctx (l.scratch v) v.blobs.size a s} (done : HashStage.Complete (v := v) h xs log t) :
    Fixed s t := by
  apply (randomFixed ctx false s).trans
  have same := done.hash.result.saved
  have eq (j : Fin 8) := congrArg (fun w : Vector (BitVec 64) 8 => w.get j) same
  have stable := done.hash.result.untouched
  exact ⟨eq 1,eq 2,eq 3,eq 4,eq 5,eq 6,eq 7,
    stable 25 (by decide),stable 26 (by decide),stable 27 (by decide),eq 0⟩

theorem hashCursor {h : HashStage.Site ctx (l.scratch v) v.blobs.size a s} (done : HashStage.Complete (v := v) h xs log t) :
    t.reg 24 = s.reg 24 := by
  refine Eq.trans done.hash.returns.cursor ?_
  unfold HashStage.entry
  simp (config := {decide := true}) [RandomArgs.launch,Calls.entered,execute,RandomArgs.ops,
    mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg]

theorem reductionFixed {base : Address} {g : Reduction.Grant base s}
    (ran : Reduction.Run g body t) : Fixed s t := by
  obtain ⟨_,_,_,_,_,run,_⟩ := ran
  have result := Crypto.Kzg.Challenge.RISCV64.Digest.real_control run g.original
  exact (Preserves.fixed result.2.2.1).baseRegs

theorem reducedFixed {h : Reduction.Site ctx (l.scratch v) v.blobs.size s} (done : Reduction.Complete v a h xs body t) :
    Fixed s t := by
  have front := randomFixed ctx true s
  have back := reductionFixed done.run
  exact front.trans back

#print axioms randomFixed
#print axioms hashFixed
#print axioms hashCursor
#print axioms reductionFixed
#print axioms reducedFixed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
