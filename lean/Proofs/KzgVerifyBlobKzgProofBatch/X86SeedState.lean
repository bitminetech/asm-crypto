import Proofs.KzgVerifyBlobKzgProofBatch.X86SeedEntry

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copies_one_effect insertedLiteral)
open Crypto.Kzg.FrPow.X86_64 (initialized_words inserted_regs inserted_pc inserted_live)
open Crypto.X86_64 (byteView_write64)
open Crypto.Poly1305.X86_64 (load_word_effect)

variable {n cap : Nat} {rgn : Region}

theorem keepInitial (s : Cpu) (live : s.ms = none) : Fixed s (execute selectOps s) := by
  simp only [execute,selectOps,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live]
  simp (disch := first | exact live | rfl) only [step_lea]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne]

theorem Start.changed (h : Start ctx rgn n s) (ready : Crypto.Kzg.BatchImages.Workspace.Ready rgn cap n) (pos : 0 < n) :
    Fixed s (out s) ∧
    ∃ m : Arm64.Memory, Crypto.Kzg.BatchInverse.Outside (cell rgn n 0 false) (Crypto.X86_64.byteView s.mem) m ∧
      (Crypto.X86_64.byteView (out s).mem) = m.write64 (s.regs.get .rsp + 80#64) 1#64 := by
  let u := execute selectOps s
  let tmp := insertedLiteral u
  obtain ⟨a,b,_,mem,sp,live⟩ := selected s _ h.pc h.live
  rw [h.dest] at b
  have store := initialized_words u (by unfold u;rw [a];exact h.pool.valid)
    (by unfold u;rw [b];exact (usable ready pos false).valid)
    (by unfold u;rw [a,b];exact h.pool.free ready pos)
  have finish : out s = execute reset tmp := by
    rw [out,ops,execute_append,execute_append,copies_one_effect _ live]
  have stack : tmp.regs.get .rsp = s.regs.get .rsp := (inserted_regs u .rsp (by decide)).trans sp
  obtain ⟨ram,regs,_,_⟩ := reset_effect tmp ((inserted_live u).trans live)
  rw [finish]
  refine ⟨?_,Crypto.HMACSHA256.ARM64.writeWords (byteView s.mem) (cell rgn n 0 false).base
    (fun i => (byteView s.mem).read64 (literal ctx.base + BitVec.ofNat 64 (8 * i))) 4,?_,?_⟩
  · apply (keepInitial s h.live).trans
    constructor <;> rw [regs] <;> exact inserted_regs u _ (by decide)
  · exact (BatchInverse.stored_copy (byteView s.mem) _ (usable ready pos false).valid rfl (literal ctx.base)).frame
  · unfold u at store
    rw [a,b,mem] at store
    rw [ram,stack,byteView_write64]
    exact congrArg (fun m : Arm64.Memory => m.write64 (s.regs.get .rsp + 80#64) 1#64) store

#print axioms keepInitial
#print axioms Start.changed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
