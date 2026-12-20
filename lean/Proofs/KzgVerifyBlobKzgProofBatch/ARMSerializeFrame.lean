import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptStart
import Proofs.KzgVerifyBlobKzgProofBatch.CallerBorrow

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


theorem preserves (y : Bool) (p : Placement) (base : BitVec 64) (s : State) (access : Granted y s) :
    Preserves s (launch y p base s) := by
  obtain ⟨align,read⟩ := access
  have aligned := beq_iff_eq.mp align
  cases y <;> constructor <;> simp (config := {decide := true}) [launch,Calls.entered,State.setPC,runDecoded,ops,Calculate.indexed,slot,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc,aligned] at read ⊢
  all_goals simp [read]

#print axioms preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.FrToBytes.ARM64 (stackRegion)
open Arm64 (State)
open EncodeArgs (launch)
variable {ctx : Context} {l : BlobRow} {y : Bool} {s t u : State} {time : Nat} {args body : Events}
  {caller : Caller.Layout} {v : Input} {k : Stack}

theorem Leg.preserves (leg : Leg ctx l y s time args body u) : Preserves s u := by
  obtain ⟨_,c,valid,walk⟩ := leg
  exact (EncodeArgs.preserves y ctx.profile ctx.base s c.start.read).trans
    (Preserves.stable walk.callRun.result.abi.nonvolatile)

theorem Leg.kept (leg : Leg ctx l y s time args body u)
    (q : Address) (guard : ctx.parent.protected q)
    (away : ¬(Crypto.HMACSHA256.stackRegion (s.sp) 256).Contains q)
    (miss : ¬(Transcript.scalar l.scratch l.count l.index y).Contains q) :
    u.mem.cells q = s.mem.cells q := by
  obtain ⟨_,c,valid,walk⟩ := leg
  obtain ⟨_,_,_,_,_,stack,ram,_⟩ := c.start.enter
  have out := c.start.regions.2
  rw [← out] at miss
  rw [← stack] at away
  rw [← ram]
  exact walk.callRun.kept q guard (fun hit => hit.elim away miss)

theorem Leg.effect (leg : Leg ctx l y s time args body u)
    (space : Caller.Space caller v k) (held : Caller.Borrow ctx.parent caller v k)
    (scratch : l.scratch = caller.scratch v) (fits : 256 ≤ k.depth)
    (stack : s.sp = k.child) :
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
