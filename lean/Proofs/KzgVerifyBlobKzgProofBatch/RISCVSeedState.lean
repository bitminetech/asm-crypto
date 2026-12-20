import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedEntry

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.BlsG1Neg (copied_words_memory)
open PointArgs (Path)
open Crypto.BlsXmd.RISCV64 (ins lift mov add li)
open Crypto.Poly1305.RISCV64 (Op)

variable {n cap : Nat} {rgn : Region}

theorem keepInitial (s : CPU) : Fixed s (initial s) ∧ (initial s).reg 24 = s.mem.read64 (s.reg 2) := by
  refine ⟨?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [initial,execute,selectOps,ins,lift,li,mov,add,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.put,CPU.advance,CPU.reg]
  · simp (config := {decide := true}) [initial,execute,selectOps,ins,lift,li,mov,add,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.put,CPU.advance,CPU.reg,Crypto.RISCV64.Width.load]

theorem keepCopies (s : CPU) (n : Nat) : Fixed s (copies s n) ∧ (copies s n).reg 24 = s.reg 24 := by
  have step (t : CPU) : Fixed t (tick t) ∧ (tick t).reg 24 = t.reg 24 := by
    constructor
    · constructor <;> simp (config := {decide := true}) [tick,CPU.write,CPU.put,CPU.reg]
    · simp (config := {decide := true}) [tick,CPU.write,CPU.put,CPU.reg]
  induction n with
  | zero => exact ⟨by constructor <;> rfl,rfl⟩
  | succ n ih => exact ⟨ih.1.trans (step _).1,(step _).2.trans ih.2⟩

theorem keepReset (s : CPU) : Fixed s (execute reset s) ∧ (execute reset s).reg 24 = s.reg 24 := by
  constructor
  · constructor <;> simp (config := {decide := true}) [execute,reset,ins,lift,li,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.put,CPU.advance,CPU.reg,CPU.write]
  · simp (config := {decide := true}) [execute,reset,ins,lift,li,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.put,CPU.advance,CPU.reg,CPU.write]

theorem Start.changed (h : Start ctx rgn n s) (ready : Crypto.Kzg.BatchImages.Workspace.Ready rgn cap n) (pos : 0 < n) :
    Fixed s (out s) ∧ (out s).reg 24 = s.mem.read64 (s.reg 2) ∧
    ∃ m : Arm64.Memory, Crypto.Kzg.BatchInverse.Outside (cell rgn n 0 false) s.mem m ∧
      (out s).mem = m.write64 (s.reg 2 + 40#64) 1#64 := by
  obtain ⟨a,b,_,_,m,_⟩ := selected s _ h.pc
  rw [h.dest] at b
  have copy := written (initial s)
  change (initial s).reg 29#5 = _ at a
  change (initial s).reg 30#5 = _ at b
  change (initial s).mem = _ at m
  rw [a,b,m,copied_words_memory 4 s.mem (literal ctx.base) (cell rgn n 0 false).base h.pool.valid (usable ready pos false).valid
    (h.pool.free ready pos)] at copy
  have stack := (h.cursor 4 (by decide)).2.2.2
  have p := keepInitial s
  have q := keepCopies (initial s) 4
  have w := keepReset (copies (initial s) 4)
  refine ⟨(p.1.trans q.1).trans w.1,w.2.trans (q.2.trans p.2),Crypto.HMACSHA256.ARM64.writeWords s.mem
    (cell rgn n 0 false).base (fun i => s.mem.read64 (literal ctx.base + BitVec.ofNat 64 (8 * i))) 4,?_,?_⟩
  · exact (BatchInverse.stored_copy s.mem _ (usable ready pos false).valid rfl (literal ctx.base)).frame
  · rw [out,(reset_effect _).1,stack,copy]

#print axioms keepInitial
#print axioms keepCopies
#print axioms keepReset
#print axioms Start.changed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
