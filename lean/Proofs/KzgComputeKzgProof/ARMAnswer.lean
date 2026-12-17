import Proofs.KzgComputeKzgProof.ARMStages
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Trace}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

def encodeLeg (base : Word) (s : State) : Trace := encodeTrace base (localStack s)
def successLeg (base : Word) (s : State) : Trace :=
  successTrace base (localStack s)

structure AtWrite (c : Invocation rom base s size) (st : TrustedSetup) (v : State) : Prop where
  entry : Writing c v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 168#64
  value : reference size st (source s) (inputZ s) = (0,some
    (⟨(readWords v.mem (buffers s size).output.base).bytes⟩,
      FrToBytes.referenceBytes (Crypto.ChaCha20.readBytes v.mem (buffers s size).value.base 32)))

theorem Destination.finish (a : Destination c st u)
    (p : Checked c env fpcr k es v) (h : Conditions c st) (idle : Idle c v)
    (resume : Resume s u v)
    (pc : v.pc = u.readReg64 .lr)
    (bytes : (readWords v.mem (buffers s size).output.base).bytes =
      Crypto.BlsG1Compress.reference (readPoint u.mem (buffers s size).point.base))
    (y : v.readReg64 .x24 = u.readReg64 .x24) (offset : v.readReg64 .x26 = u.readReg64 .x26)
    (value : ∀ p, (buffers s size).value.Contains p → v.mem.cells p = u.mem.cells p) :
    ∃ w, Checked c env fpcr (k + 8) (es ++ encodeLeg base s) w ∧ AtWrite c st w := by
  have after := a.anchor.after resume
  obtain ⟨w,turn⟩ :=
    launch_encode env es.length idle a.call.fit after (pc.trans a.link)
      (y.trans a.y) (offset.trans a.scalar)
  have next := p.step turn.run (by change 3 ≤ 8;decide)
  rw [after.stack] at next
  have fit := a.call.ready
  have eq : readWords w.mem (buffers s size).output.base = readWords v.mem (buffers s size).output.base :=
    Crypto.BlsFp2Mul.read_field_agree _ c.mapping.output (fun p hp =>
      (turn.kept.output p (.inl hp)))
  have val : BatchInverse.residue w.mem (buffers s size).value.base =
      BatchInverse.residue u.mem (buffers s size).value.base :=
    BatchInverse.scalar_same (a := (buffers s size).value) fit.value_valid rfl
      (fun p hit => ((turn.kept.scratch p (fit.value_inside p hit))).trans (value p hit))
  refine ⟨_,next,⟨turn.call,turn.args,turn.intact,h.encode⟩,turn.anchor,turn.link,?_⟩
  rw [a.value,eq,bytes,← ExtendedCells.serialized,val,ExtendedCells.serialized]
  rfl

theorem AtWrite.finish (a : AtWrite c st u) (p : Checked c env fpcr k es u)
    (run : WriteRun a.entry env es.length f v)
    (bound : f.length ≤ encodeLimit) :
    ∃ w, Checked c env fpcr (k + encodeLimit + 8) ((es ++ f) ++ successLeg base s) w ∧
      Restoring c st w 172 := by
  have after := a.anchor.after run.resume
  have past := p.write run bound
  obtain ⟨w,turn⟩ :=
    mark_success env (es ++ f).length run.idle.toIntact after (run.pc.trans a.link)
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  rw [after.stack] at next
  have eq : readWords v.mem (buffers s size).output.base = readWords u.mem (buffers s size).output.base :=
    Crypto.BlsFp2Mul.read_field_agree _ c.mapping.output (fun p hp =>
      (run.proof_bytes p hp))
  refine ⟨_,next,turn.intact,turn.resume,turn.pc,.inl rfl,?_,?_⟩
  · rw [a.value,answer,turn.result,if_pos rfl,turn.kept.delivered_eq,delivered,eq,run.value]
  · intro ne
    exact (ne turn.result).elim

#print axioms AtWrite.finish

end Crypto.Kzg.ComputeKzgProof.ARM64
