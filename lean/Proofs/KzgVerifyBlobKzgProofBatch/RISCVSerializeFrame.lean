import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptStart
import Proofs.KzgVerifyBlobKzgProofBatch.CallerBorrow

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


theorem preserves (y : Bool) (p : Placement) (base : BitVec 64) (s : CPU) :
    Preserves s (launch y p base s) := by
  cases y <;> constructor <;> simp (config := {decide := true}) [launch,Calls.entered,execute,ops,
    add,mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.EncodeArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.FrToBytes.RISCV64 (stackRegion)
open Crypto.RISCV64 (CPU)
open EncodeArgs (launch)
variable {ctx : Context} {l : BlobRow} {y : Bool} {s t u : CPU} {time : Nat} {args body : Events}
  {caller : Caller.Layout} {v : Input} {k : Stack}

theorem Leg.preserves (leg : Leg ctx l y s time args body u) : Preserves s u := by
  obtain ⟨_,c,valid,_,walk⟩ := leg
  exact (EncodeArgs.preserves y ctx.profile ctx.base s).trans
    (Preserves.fixed walk.callRun.result.saved)

theorem Leg.kept (leg : Leg ctx l y s time args body u)
    (q : Address) (guard : ctx.parent.protected q)
    (away : ¬(Crypto.HMACSHA256.stackRegion (s.reg 2) 368).Contains q)
    (miss : ¬(Transcript.scalar l.scratch l.count l.index y).Contains q) :
    u.mem.cells q = s.mem.cells q := by
  obtain ⟨_,c,valid,_,walk⟩ := leg
  obtain ⟨_,_,_,_,_,stack,ram⟩ := c.start.enter
  have out := c.start.regions.2
  rw [← out] at miss
  rw [← stack] at away
  rw [← ram]
  exact walk.callRun.kept q guard (fun hit => hit.elim miss away)

theorem Leg.effect (leg : Leg ctx l y s time args body u)
    (space : Caller.Space caller v k) (held : Caller.Borrow ctx.parent caller v k)
    (scratch : l.scratch = caller.scratch v) (fits : 368 ≤ k.depth)
    (stack : s.reg 2 = k.child) :
    Caller.Scheduled ctx.parent caller v k s.mem u.mem := by
  have valid : l.Valid := by obtain ⟨_,_,v,_⟩ := leg; exact v
  have area := (Transcript.scalar_usable valid.ready valid.range y).1
  rw [scratch] at area
  apply space.scheduled held fits area
  intro q guard away _slot miss
  apply leg.kept q guard
  · rw [stack]
    exact away
  · unfold Transcript.scalar
    rw [scratch]
    exact miss

#print axioms Leg.preserves
#print axioms Leg.kept
#print axioms Leg.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
