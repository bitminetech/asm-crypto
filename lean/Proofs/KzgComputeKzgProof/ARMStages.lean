import Proofs.KzgComputeKzgProof.ARMScalarStep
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

def openingLeg (base : Word) (s : State) : Trace := openingTrace base (localStack s)

structure Positioned (c : Invocation rom base s size) (st : TrustedSetup) (v : State) : Prop where
  entry : Opening c st v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 144#64
  dest : v.readReg64 .x23 = (buffers s size).dest
  y : v.readReg64 .x24 = (buffers s size).y
  scalar : v.readReg64 .x26 = (buffers s size).scalar.base

theorem ScalarDecision.proceed (p : Checked c env fpcr k es u) (a : Conditions c st)
    (start : ScalarDecision c u) (ok : pointCode s = 0) :
    ∃ w, Checked c env fpcr (k + 8) (es ++ openingLeg base s) w ∧ Positioned c st w := by
  have pc : u.pc = base + 116#64 := by rw [start.site,if_pos ok]
  obtain ⟨w,turn⟩ :=
    launch_opening env es.length start.idle start.fit start.resume pc start.setup start.dest start.poly start.y start.scalar
  have next := p.step turn.run (by change 7 ≤ 8;decide)
  rw [start.resume.stack] at next
  have fit := turn.call.ready
  refine ⟨_,next,⟨turn.call,turn.args,turn.intact,a.opening,
    turn.intact.setup a.setup,?_,?_⟩,turn.anchor,turn.link,turn.dest,turn.y,turn.scalar⟩
  · apply start.parsed.keep fit
    exact fun p hp => (turn.kept.scratch p (fit.poly_inside p hp))
  · apply (start.accepted ok).keep fit
    exact fun p hp => (turn.kept.scratch p (fit.scalar_inside p hp))

def compressLeg (base : Word) (s : State) : Trace := compressTrace base (localStack s)

structure Destination (c : Invocation rom base s size) (st : TrustedSetup) (v : State) : Prop where
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 156#64
  y : v.readReg64 .x24 = (buffers s size).y
  scalar : v.readReg64 .x26 = (buffers s size).scalar.base
  valid : Crypto.BlsG1Neg.Valid (readPoint v.mem (buffers s size).point.base)
  value : reference size st (source s) (inputZ s) =
    (0,some (⟨(packet (buffers s size) v.mem).1⟩,(packet (buffers s size) v.mem).2))

theorem Positioned.next (p : Checked c env fpcr k es u) (a : Conditions c st)
    (start : Positioned c st u)
    (run : OpeningRun start.entry env es.length f v)
    (bound : f.length ≤ limit) :
    ∃ w, Checked c env fpcr (k + limit + 8) ((es ++ f) ++ compressLeg base s) w ∧
      Destination c st w := by
  have past := p.compute run bound
  have after := start.anchor.after run.resume
  have pc : v.pc = base + 144#64 := run.pc.trans start.link
  have dest : v.readReg64 .x23 = (buffers s size).dest :=
    (run.result.saved 6).trans start.dest
  have y : v.readReg64 .x24 = (buffers s size).y :=
    (run.result.saved 7).trans start.y
  have scalar : v.readReg64 .x26 = (buffers s size).scalar.base :=
    (run.result.saved 9).trans start.scalar
  obtain ⟨w,turn⟩ :=
    launch_compress env (es ++ f).length run.idle start.entry.call.fit after pc dest y scalar
  have next := past.step turn.run (by change 3 ≤ 8;decide)
  rw [after.stack] at next
  have fit := turn.call.ready
  have eq : readPoint w.mem (buffers s size).point.base = readPoint v.mem (buffers s size).point.base :=
    G1Fft.same_point fit.point_valid rfl
      (fun p hit => (turn.kept.scratch p (fit.point_inside p hit)))
  have val : BatchInverse.residue w.mem (buffers s size).value.base =
      BatchInverse.residue v.mem (buffers s size).value.base :=
    BatchInverse.scalar_same (a := (buffers s size).value) fit.value_valid rfl
      (fun p hit => (turn.kept.scratch p (fit.value_inside p hit)))
  refine ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,turn.y,turn.scalar,?_,?_⟩
  · rw [eq];exact run.value.valid
  · have result := run.value.equation
    change reference size st (source s) (inputZ s) = _ at result
    simp only [packet,eq,← ExtendedCells.serialized,val] at result ⊢
    exact result

#print axioms Positioned.next

end Crypto.Kzg.ComputeKzgProof.ARM64
