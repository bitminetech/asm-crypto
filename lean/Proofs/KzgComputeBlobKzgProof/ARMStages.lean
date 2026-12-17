import Proofs.KzgComputeBlobKzgProof.ARMToChallenge
import Proofs.KzgComputeBlobKzgProof.ARMFailures
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es : Record} {f : Trace} {image : HashImage}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

structure Conditions (image : HashImage) (c : Invocation rom base s size) (st : TrustedSetup) : Prop where
  setup : Setup (buffers s size) st s.mem
  validate : ValidationLoad c
  hash : HashLoad image c
  opening : OpeningLoaded c
  compress : CompressionLoaded c

def openingLeg (base : Word) (s : State) : Trace := openingTrace base (localStack s)

structure Positioned (image : HashImage) (c : Invocation rom base s size) (st : TrustedSetup) (v : State) : Prop where
  entry : Opening c st v
  anchor : Anchor (finalOrigin s v) v
  vectors : VectorFrame image s v
  link : v.readReg64 .lr = base + 168#64
  dest : v.readReg64 .x23 = (buffers s size).dest
  scalar : v.readReg64 .x25 = (buffers s size).scalar.base

theorem Hashing.proceed (p : Checked image c env fpcr k es u) (a : Conditions image c st)
    (start : Hashing c u)
    (run : HashRun a.hash start env fpcr es.length f v) :
    ∃ w, Checked image c env fpcr (k + hashBound image base s size + 8) (es ++ record f ++ record (openingLeg base s)) w ∧ Positioned image c st w := by
  have past := p.hash run
  obtain ⟨decoded,back,pc,setup,dest,poly,scalar,frame⟩ := resume_hash start run
  obtain ⟨w,turn⟩ :=
    launch_opening env (es ++ record f).length run.idle start.call.fit back pc setup dest poly scalar
  have next := past.step turn.run (by change 7 ≤ 8;decide)
  rw [back.stack] at next
  have fit := turn.call.ready
  refine ⟨_,next,⟨turn.call,turn.args,turn.intact,a.opening,
    turn.intact.setup a.setup,?_,?_⟩,⟨turn.anchor.thread,rfl,turn.anchor.fpsr,turn.anchor.x18⟩,frame.next turn.anchor.vectors,turn.link,turn.dest,turn.scalar⟩
  · apply run.unchanged.1.keep fit
    exact fun p hp => (turn.kept.scratch p (fit.poly_inside p hp))
  · apply decoded.keep fit
    exact fun p hp => (turn.kept.scratch p (fit.scalar_inside p hp))

def compressLeg (base : Word) (s : State) : Trace := compressTrace base (localStack s)

structure Destination (image : HashImage) (c : Invocation rom base s size) (st : TrustedSetup) (v : State) : Prop where
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  anchor : Anchor (finalOrigin s v) v
  vectors : VectorFrame image s v
  link : v.readReg64 .lr = base + 180#64
  scalar : v.readReg64 .x25 = (buffers s size).scalar.base
  valid : Crypto.BlsG1Neg.Valid (readPoint v.mem (buffers s size).point.base)
  value : reference size st (source s) (commitmentBytes s) =
    (0,some ⟨Crypto.BlsG1Compress.reference (readPoint v.mem (buffers s size).point.base)⟩)

theorem Anchor.follow {origin : State} (h : Anchor origin u) (r : Resume s u v) : Resume s origin v :=
  ⟨r.stack,r.live,r.thread.trans h.thread,r.vectors.trans h.vectors,r.fpsr.trans h.fpsr,r.x18.trans h.x18⟩

theorem Positioned.next (p : Checked image c env fpcr k es u) (a : Conditions image c st)
    (start : Positioned image c st u)
    (run : OpeningRun start.entry env es.length f v)
    (bound : f.length ≤ limit) :
    ∃ w, Checked image c env fpcr (k + limit + 8) ((es ++ record f) ++ record (compressLeg base s)) w ∧
      Destination image c st w := by
  have past := p.compute run bound
  have after := start.anchor.follow run.resume
  have pc : v.pc = base + 168#64 := run.pc.trans start.link
  have dest : v.readReg64 .x23 = (buffers s size).dest :=
    (run.result.saved 6).trans start.dest
  have scalar : v.readReg64 .x25 = (buffers s size).scalar.base :=
    (run.result.saved 8).trans start.scalar
  obtain ⟨w,turn⟩ :=
    launch_compress env (es ++ record f).length run.idle start.entry.call.fit after pc dest scalar
  have next := past.step turn.run (by change 3 ≤ 8;decide)
  rw [after.stack] at next
  have fit := turn.call.ready
  have eq : readPoint w.mem (buffers s size).point.base = readPoint v.mem (buffers s size).point.base :=
    G1Fft.same_point fit.point_valid rfl
      (fun p hit => (turn.kept.scratch p (fit.point_inside p hit)))
  refine ⟨_,next,turn.call,turn.args,turn.intact,⟨turn.anchor.thread,rfl,turn.anchor.fpsr,turn.anchor.x18⟩,start.vectors.next turn.anchor.vectors,turn.link,turn.scalar,?_,?_⟩
  · rw [eq];exact run.value.valid
  · rw [eq];exact run.value.equation

#print axioms Positioned.next

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
