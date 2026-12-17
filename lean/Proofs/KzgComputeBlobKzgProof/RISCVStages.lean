import Proofs.KzgComputeBlobKzgProof.RISCVToChallenge
import Proofs.KzgComputeBlobKzgProof.RISCVFailures
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es : Record} {f : Trace} {image : HashImage}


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
  window : required ≤ size → CompressionRAM s size

def openingLeg (base : Addr) (s : CPU) : Trace := openingTrace base

structure Positioned (image : HashImage) (c : Invocation rom base s size) (st : TrustedSetup) (v : CPU) : Prop where
  entry : Opening c st v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 140#64
  dest : v.reg 21#5 = (buffers s size).dest
  scalar : v.reg 23#5 = (buffers s size).scalar.base

theorem Hashing.proceed (p : Checked image c env k es m u) (a : Conditions image c st)
    (start : Hashing c u)
    (run : HashRun (m := m) a.hash start env es.length f n v) :
    ∃ new w, Checked image c env (k + hashBound + 8) (es ++ record f ++ record (openingLeg base s)) new w ∧ Positioned image c st w := by
  have past := p.hash run
  obtain ⟨decoded,back,pc,setup,dest,poly,scalar⟩ := resume_hash start run
  obtain ⟨new,w,turn⟩ :=
    launch_opening env (es ++ record f).length (env.board.of_system past.system) past.state run.idle start.call.fit back pc setup dest poly scalar
  have next := past.step turn.run (by change 7 ≤ 8;decide)
  have fit := turn.call.ready
  refine ⟨_,_,next,⟨turn.call,turn.args,turn.intact,a.opening,
    turn.intact.setup a.setup,?_,?_⟩,turn.anchor,turn.link,turn.dest,turn.scalar⟩
  · apply run.unchanged.1.keep fit
    exact fun p hp => (turn.kept.scratch p (fit.poly_inside p hp))
  · apply decoded.keep fit
    exact fun p hp => (turn.kept.scratch p (fit.scalar_inside p hp))

def compressLeg (base : Addr) (s : CPU) : Trace := compressTrace base

structure Destination (image : HashImage) (c : Invocation rom base s size) (st : TrustedSetup) (v : CPU) : Prop where
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 150#64
  scalar : v.reg 23#5 = (buffers s size).scalar.base
  valid : Crypto.BlsG1Neg.Valid (readPoint v.mem (buffers s size).point.base)
  value : reference size st (source s) (commitmentBytes s) =
    (0,some ⟨Crypto.BlsG1Compress.reference (readPoint v.mem (buffers s size).point.base)⟩)

theorem Positioned.next (p : Checked image c env k es m u) (a : Conditions image c st)
    (start : Positioned image c st u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : OpeningRun start.entry env es.length board initial f n v)
    (bound : f.length ≤ limit) :
    ∃ new w, Checked image c env (k + limit + 8) ((es ++ record f) ++ record (compressLeg base s)) new w ∧
      Destination image c st w := by
  have past := p.compute run bound
  have after := start.anchor.after run.resume
  have pc : v.pc = base + 140#64 := run.pc.trans start.link
  have dest : v.reg 21#5 = (buffers s size).dest :=
    (run.result.saved 6).trans start.dest
  have scalar : v.reg 23#5 = (buffers s size).scalar.base :=
    (run.result.saved 8).trans start.scalar
  obtain ⟨new,w,turn⟩ :=
    launch_compress env (es ++ record f).length (env.board.of_system past.system) past.state run.idle start.entry.call.fit after pc dest scalar
  have next := past.step turn.run (by change 3 ≤ 8;decide)
  have fit := turn.call.ready
  have eq : readPoint w.mem (buffers s size).point.base = readPoint v.mem (buffers s size).point.base :=
    G1Fft.same_point fit.point_valid rfl
      (fun p hit => (turn.kept.scratch p (fit.point_inside p hit)))
  refine ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,turn.scalar,?_,?_⟩
  · rw [eq];exact run.value.valid
  · rw [eq];exact run.value.equation

#print axioms Positioned.next

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
