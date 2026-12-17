import Proofs.KzgBlobToKzgCommitment.ARMPhases
import Proofs.KzgBlobToKzgCommitment.ARMLaunchLincomb
import Proofs.KzgBlobToKzgCommitment.ARMLaunchCompress
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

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

structure Conditions (c : Invocation rom base s size) (st : TrustedSetup) : Prop where
  setup : Setup (buffers s size) st s.mem
  linear : LinearImage c
  compress : CompressionLoaded c

def linearLeg (base : Word) (s : State) (size : Nat) : Trace :=
  lincombTrace base (localStack s) (buffers s size).length.base (buffers s size).arena.base

structure Positioned (c : Invocation rom base s size) (st : TrustedSetup) (v : State) : Prop where
  entry : BoundedEntry c st (source s) v
  intact : Intact c v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 156#64
  dest : v.readReg64 .x22 = (buffers s size).dest
  point : v.readReg64 .x24 = (buffers s size).point.base

theorem Decision.proceed (p : Checked c env fpcr k es u) (a : Conditions c st)
    (start : Decision c u) (ok : codeFor s = 0) :
    ∃ w, Checked c env fpcr (k + 24) (es ++ linearLeg base s size) w ∧ Positioned c st w := by
  have pc : u.pc = base + 88#64 := by rw [start.site,if_pos ok]
  obtain ⟨w,turn⟩ :=
    launch_lincomb env es.length start.idle start.fit start.resume pc start.setup start.poly start.dest
  have next := p.add (j := 24) (.wrap p.path turn.run (lift_schedule turn.run.path _)) turn.run.access
    (by change 17 ≤ 24;decide)
  rw [start.resume.stack] at next
  have data := stored (u := u) (v := w) turn.call.ready turn.kept.scratch
  have proof := bounded_entry turn.call turn.args a.linear
    (turn.intact.setup a.setup) (start.accepted ok) data
  exact ⟨w,next,proof,turn.intact,turn.anchor,turn.link,turn.dest,turn.point⟩

def compressLeg (base : Word) (s : State) : Trace :=
  compressTrace base (localStack s)

structure Destination (c : Invocation rom base s size) (st : TrustedSetup) (v : State) : Prop where
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 168#64
  valid : Crypto.BlsG1Neg.Valid (readPoint v.mem (buffers s size).point.base)
  value : reference size st (source s) = (0,some ⟨Crypto.BlsG1Compress.reference
    (readPoint v.mem (buffers s size).point.base)⟩)

theorem Positioned.next (p : Checked c env fpcr k es u)
    (start : Positioned c st u)
    (run : LinearRun c env es.length u f v)
    (bound : f.length ≤ limit) (r : LinearReturn c st (source s) u v) :
    ∃ w, Checked c env fpcr (k + limit + 8) ((es ++ f) ++ compressLeg base s) w ∧
      Destination c st w := by
  have past := p.linear run bound
  have after := start.anchor.after r.resume
  have pc : v.pc = base + 156#64 := r.pc.trans start.link
  obtain ⟨w,turn⟩ :=
    launch_compress env (es ++ f).length r.idle start.entry.call.fit after pc
      (r.point.trans start.point) (r.dest.trans start.dest)
  have next := past.step turn.run (by change 3 ≤ 8;decide)
  rw [after.stack] at next
  have eq : readPoint w.mem (buffers s size).point.base =
      readPoint v.mem (buffers s size).point.base := by
    apply G1Fft.same_point turn.call.ready.point_valid rfl
    intro p hit
    exact (turn.kept.scratch p (turn.call.ready.point_inside p hit))
  refine ⟨w,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,?_,?_⟩
  · rw [eq];exact r.valid
  · rw [eq];exact r.value

#print axioms Positioned.next
end Crypto.Kzg.BlobToKzgCommitment.ARM64
