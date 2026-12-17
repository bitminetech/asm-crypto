import Proofs.KzgBlobToKzgCommitment.RISCVPhases
import Proofs.KzgBlobToKzgCommitment.RISCVLaunchLincomb
import Proofs.KzgBlobToKzgCommitment.RISCVLaunchCompress
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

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

structure Conditions (c : Invocation rom base s size) (st : TrustedSetup) : Prop where
  setup : Setup (buffers s size) st s.mem
  linear : LinearImage c
  placement : Placement c
  compress : CompressionLoaded c
  window : required ≤ size → CompressionRAM s size

def linearLeg (base : Addr) (s : CPU) (size : Nat) : Trace :=
  lincombTrace base (buffers s size).length.base (buffers s size).arena.base

structure Positioned (c : Invocation rom base s size) (st : TrustedSetup) (v : CPU) : Prop where
  entry : BoundedEntry c st (source s) v
  intact : Intact c v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 124#64
  dest : v.reg 20#5 = (buffers s size).dest
  point : v.reg 22#5 = (buffers s size).point.base

theorem Decision.proceed (p : Checked c env k es m u) (a : Conditions c st)
    (start : Decision c u) (ok : codeFor s = 0) :
    ∃ n w, Checked c env (k + 24) (es ++ linearLeg base s size) n w ∧ Positioned c st w := by
  have pc : u.pc = base + 70#64 := by rw [start.site,if_pos ok]
  obtain ⟨n,w,turn⟩ :=
    launch_lincomb env es.length (env.board.of_system p.system) p.state start.idle start.fit start.resume pc start.setup start.poly start.dest
  have next := p.add (j := 24) (.wrap p.path turn.run) turn.run.access
    (by change 20 ≤ 24;decide) turn.run.state turn.run.system
  have data := stored (u := u) (v := w) turn.call.ready turn.kept.scratch
  have proof := bounded_entry turn.call turn.args a.linear
    (turn.intact.setup a.setup) (start.accepted ok) data
  exact ⟨n,w,next,proof,turn.intact,turn.anchor,turn.link,turn.dest,turn.point⟩

def compressLeg (base : Addr) (s : CPU) : Trace :=
  compressTrace base

structure Destination (c : Invocation rom base s size) (st : TrustedSetup) (v : CPU) : Prop where
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.reg 1#5 = base + 132#64
  valid : Crypto.BlsG1Neg.Valid (readPoint v.mem (buffers s size).point.base)
  value : reference size st (source s) = (0,some ⟨Crypto.BlsG1Compress.reference
    (readPoint v.mem (buffers s size).point.base)⟩)

theorem Positioned.next (p : Checked c env k es m u)
    (start : Positioned c st u)
    (run : LinearRun c env es.length m u f n v)
    (bound : f.length ≤ limit) (r : LinearReturn c st (source s) u v) :
    ∃ new w, Checked c env (k + limit + 8) ((es ++ f) ++ compressLeg base s) new w ∧
      Destination c st w := by
  have past := p.linear run bound
  have after := start.anchor.after r.resume
  have pc : v.pc = base + 124#64 := r.pc.trans start.link
  obtain ⟨new,w,turn⟩ :=
    launch_compress env (es ++ f).length (env.board.of_system past.system) past.state r.idle start.entry.call.fit after pc
      (r.point.trans start.point) (r.dest.trans start.dest)
  have next := past.step turn.run (by change 3 ≤ 8;decide)
  have eq : readPoint w.mem (buffers s size).point.base =
      readPoint v.mem (buffers s size).point.base := by
    apply G1Fft.same_point turn.call.ready.point_valid rfl
    intro p hit
    exact (turn.kept.scratch p (turn.call.ready.point_inside p hit))
  refine ⟨new,w,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,?_,?_⟩
  · rw [eq];exact r.valid
  · rw [eq];exact r.value

#print axioms Positioned.next
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
