import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightMemory

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

open Calculate (add_step shift)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)

theorem fixed (products : Bool) (p : Placement) (base : BitVec 64) (s : Cpu) (live : s.ms = none) :
    Preserves s (launch products p base s) := by
  cases products <;> simp only [launch,Calls.entered,execute,ops,plus,List.cons_append,List.nil_append,
    List.foldl_cons,List.foldl_nil,Bool.false_eq_true,if_false,if_true]
  all_goals rw [scale_step _ .rax _ live (by decide)]
  all_goals simp (disch := first | exact live | decide | rfl) only [load_word_effect,
    lea_word_effect,add_step]
  all_goals constructor <;> simp (config := {decide := true}) [Regs.get_set_ne]

#print axioms fixed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

open Crypto.Kzg.FrMul.X86_64

theorem childRegisters {base : Address} (c : Invocation base) :
    Preserves c.cpu (Multiply.out c.cpu) := by
  have h := Crypto.Kzg.BatchInverse.X86_64.Multiply.returned c
  exact ⟨h.dest,h.source,h.count,h.input,h.output,h.index⟩

theorem Site.registers (h : Site ctx (l.scratch v) v.blobs.size i p s) :
    Preserves s (Multiply.out h.call.cpu) := by
  have before : Preserves s h.call.cpu := by
    rw [h.cpu]
    exact WeightArgs.fixed p ctx.profile ctx.base s h.start.live
  have after := childRegisters h.call
  exact before.trans after

#print axioms childRegisters
#print axioms Site.registers
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
