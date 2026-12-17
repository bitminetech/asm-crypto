import Proofs.KzgBlobToKzgCommitment.X86Phases
import Proofs.KzgBlobToKzgCommitment.X86LaunchLincomb
import Proofs.KzgBlobToKzgCommitment.X86LaunchCompress
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Trace}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

structure Conditions (c : Invocation rom profile base s size) (st : TrustedSetup) : Prop where
  setup : Setup (buffers s size) st (Crypto.X86_64.byteView s.mem)
  linear : CombinationLoaded c
  placement : Placement c
  linearPC : X86.canonical (lincombBase base) = true
  compressPC : X86.canonical (compressBase base) = true
  baseline : profile = .baseline → CompressionLoaded c
  adx : profile = .sha → ADX.CompressionLoaded c

def linearLeg (base : Val) (s : Cpu) (size : Nat) : Trace :=
  lincombTrace base (s.regs.get .rsp - 56#64) (buffers s size).length.base (buffers s size).arena.base

structure Positioned (c : Invocation rom profile base s size) (st : TrustedSetup) (v : Cpu) : Prop where
  entry : LinearEntry c st (source s) v
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 147#64
  dest : v.regs.get .r13 = (buffers s size).dest
  point : v.regs.get .r14 = (buffers s size).poly.base

theorem Decision.proceed (p : Checked c env k es u) (a : Conditions c st)
    (start : Decision c u) (ok : codeFor s = 0) :
    ∃ w, Checked c env (k + 24) (es ++ linearLeg base s size) w ∧ Positioned c st w := by
  have pc : u.rip = base + 80#64 := by rw [start.site,if_pos ok]
  obtain ⟨w,turn⟩ :=
    launch_lincomb env es.length start.idle start.fit start.resume pc a.linearPC start.setup start.poly start.dest
  have next := p.add (j := 24) (.wrap p.path turn.run) turn.run.access
    (by change 16 ≤ 24;decide)
  rw [start.resume.stack] at next
  have data := stored (u := u) (v := w) turn.call.ready turn.kept.scratch
  have proof := linear_entry turn.call turn.args a.linear
    (turn.intact.setup a.setup) (start.accepted ok) data
  exact ⟨w,next,proof,turn.intact,turn.anchor,turn.link,turn.dest,turn.point⟩

def compressLeg (base : Val) (s : Cpu) : Trace :=
  compressTrace base (s.regs.get .rsp - 56#64)

structure Destination (c : Invocation rom profile base s size) (st : TrustedSetup) (v : Cpu) : Prop where
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 163#64
  valid : Crypto.BlsG1Neg.Valid (readPoint (Crypto.X86_64.byteView v.mem) (buffers s size).point.base)
  value : reference size st (source s) = (0,some ⟨Crypto.BlsG1Compress.reference
    (readPoint (Crypto.X86_64.byteView v.mem) (buffers s size).point.base)⟩)

theorem Positioned.next (p : Checked c env k es u)
    (a : Conditions c st) (start : Positioned c st u)
    (run : LinearRun c env es.length u f v)
    (bound : f.length ≤ limit) (r : LinearReturn c st (source s) u v) :
    ∃ w, Checked c env (k + limit + 8) ((es ++ f) ++ compressLeg base s) w ∧
      Destination c st w := by
  have past := p.linear run bound
  have after := start.anchor.after r.resume
  have pc : v.rip = base + 147#64 := r.pc.trans start.link
  obtain ⟨w,turn⟩ :=
    launch_compress env (es ++ f).length r.idle start.entry.call.fit after pc a.compressPC
      (r.point.trans start.point) (r.dest.trans start.dest)
  have next := past.step turn.run (by change 3 ≤ 8;decide)
  rw [after.stack] at next
  have eq : readPoint (Crypto.X86_64.byteView w.mem) (buffers s size).point.base =
      readPoint (Crypto.X86_64.byteView v.mem) (buffers s size).point.base := by
    apply G1Fft.same_point turn.call.ready.point_valid rfl
    intro p hit
    exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (turn.call.ready.point_inside p hit))
  refine ⟨w,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,?_,?_⟩
  · rw [eq];exact r.valid
  · rw [eq];exact r.value

#print axioms Positioned.next
end Crypto.Kzg.BlobToKzgCommitment.X86_64
