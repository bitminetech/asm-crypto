import Proofs.KzgComputeKzgProof.RISCVScalarStep
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Trace}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

def openingLeg (base : Addr) (s : CPU) : Trace := openingTrace base

structure Positioned (c : Invocation rom base s size) (st : TrustedSetup) (v : CPU) : Prop where
  entry : Opening c st v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 114#64
  dest : v.reg 21#5 = (buffers s size).dest
  y : v.reg 22#5 = (buffers s size).y
  scalar : v.reg 24#5 = (buffers s size).scalar.base

theorem ScalarDecision.proceed (p : Checked c env k es m u) (a : Conditions c st)
    (start : ScalarDecision c u) (ok : pointCode s = 0) :
    ∃ new w, Checked c env (k + 8) (es ++ openingLeg base s) new w ∧ Positioned c st w := by
  have pc : u.pc = base + 92#64 := by rw [start.site,if_pos ok]
  obtain ⟨new,w,turn⟩ :=
    launch_opening env es.length (env.board.of_system p.system) p.state start.idle start.fit start.resume pc start.setup start.dest start.poly start.y start.scalar
  have next := p.step turn.run (by change 7 ≤ 8;decide)
  have fit := turn.call.ready
  refine ⟨_,_,next,⟨turn.call,turn.args,turn.intact,a.opening,
    turn.intact.setup a.setup,?_,?_⟩,turn.anchor,turn.link,turn.dest,turn.y,turn.scalar⟩
  · apply start.parsed.keep fit
    exact fun p hp => (turn.kept.scratch p (fit.poly_inside p hp))
  · apply (start.accepted ok).keep fit
    exact fun p hp => (turn.kept.scratch p (fit.scalar_inside p hp))

def compressLeg (base : Addr) (s : CPU) : Trace := compressTrace base

structure Destination (c : Invocation rom base s size) (st : TrustedSetup) (v : CPU) : Prop where
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 124#64
  y : v.reg 22#5 = (buffers s size).y
  scalar : v.reg 24#5 = (buffers s size).scalar.base
  valid : Crypto.BlsG1Neg.Valid (readPoint v.mem (buffers s size).point.base)
  value : reference size st (source s) (inputZ s) =
    (0,some (⟨(packet (buffers s size) v.mem).1⟩,(packet (buffers s size) v.mem).2))

theorem Positioned.next (p : Checked c env k es m u) (a : Conditions c st)
    (start : Positioned c st u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : OpeningRun start.entry env es.length board initial f n v)
    (bound : f.length ≤ limit) :
    ∃ new w, Checked c env (k + limit + 8) ((es ++ f) ++ compressLeg base s) new w ∧
      Destination c st w := by
  have past := p.compute run bound
  have after := start.anchor.after run.resume
  have pc : v.pc = base + 114#64 := run.pc.trans start.link
  have dest : v.reg 21#5 = (buffers s size).dest :=
    (run.result.saved 6).trans start.dest
  have y : v.reg 22#5 = (buffers s size).y :=
    (run.result.saved 7).trans start.y
  have scalar : v.reg 24#5 = (buffers s size).scalar.base :=
    (run.result.saved 9).trans start.scalar
  obtain ⟨new,w,turn⟩ :=
    launch_compress env (es ++ f).length (env.board.of_system past.system) past.state run.idle start.entry.call.fit after pc dest y scalar
  have next := past.step turn.run (by change 3 ≤ 8;decide)
  have fit := turn.call.ready
  have eq : readPoint w.mem (buffers s size).point.base = readPoint v.mem (buffers s size).point.base :=
    G1Fft.same_point fit.point_valid rfl
      (fun p hit => (turn.kept.scratch p (fit.point_inside p hit)))
  have val : BatchInverse.residue w.mem (buffers s size).value.base =
      BatchInverse.residue v.mem (buffers s size).value.base :=
    BatchInverse.scalar_same (a := (buffers s size).value) fit.value_valid rfl
      (fun p hit => (turn.kept.scratch p (fit.value_inside p hit)))
  refine ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,turn.y,turn.scalar,?_,?_⟩
  · rw [eq];exact run.value.valid
  · have result := run.value.equation
    change reference size st (source s) (inputZ s) = _ at result
    simp only [packet,eq,← ExtendedCells.serialized,val] at result ⊢
    exact result

#print axioms Positioned.next

end Crypto.Kzg.ComputeKzgProof.RISCV64
