import Proofs.KzgComputeKzgProof.X86ScalarStep
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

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

def openingLeg (base : Val) (s : Cpu) : Trace := openingTrace base (s.regs.get .rsp - 56#64)

structure Positioned (c : Invocation rom profile base s size) (st : TrustedSetup) (v : Cpu) : Prop where
  entry : Opening c st v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 144#64
  dest : v.regs.get .r14 = (buffers s size).dest
  y : v.regs.get .r15 = (buffers s size).y
  poly : v.regs.get .r13 = (buffers s size).poly.base

theorem ScalarDecision.proceed (p : Checked c env k es u) (a : Conditions c st)
    (start : ScalarDecision c u) (ok : pointCode s = 0) :
    ∃ w, Checked c env (k + 8) (es ++ openingLeg base s) w ∧ Positioned c st w := by
  have pc : u.rip = base + 105#64 := by rw [start.site,if_pos ok]
  obtain ⟨w,turn⟩ :=
    launch_opening env es.length start.idle start.fit start.resume pc a.openingPC start.setup start.dest start.poly start.y
  have next := p.step turn.run (by change 7 ≤ 8;decide)
  rw [start.resume.stack] at next
  have fit := turn.call.ready
  refine ⟨_,next,⟨turn.call,turn.args,turn.intact,a.opening,
    turn.intact.setup a.setup,?_,?_⟩,turn.anchor,turn.link,turn.dest,turn.y,turn.poly⟩
  · apply start.parsed.keep fit
    exact fun p hp => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (fit.poly_inside p hp))
  · apply (start.accepted ok).keep fit
    exact fun p hp => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (fit.scalar_inside p hp))

def compressLeg (base : Val) (s : Cpu) : Trace := compressTrace base (s.regs.get .rsp - 56#64)

structure Destination (c : Invocation rom profile base s size) (st : TrustedSetup) (v : Cpu) : Prop where
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 159#64
  y : v.regs.get .r15 = (buffers s size).y
  poly : v.regs.get .r13 = (buffers s size).poly.base
  valid : Crypto.BlsG1Neg.Valid (readPoint (Crypto.X86_64.byteView v.mem) (buffers s size).point.base)
  value : reference size st (source s) (inputZ s) =
    (0,some (⟨(packet (buffers s size) (Crypto.X86_64.byteView v.mem)).1⟩,(packet (buffers s size) (Crypto.X86_64.byteView v.mem)).2))

theorem Positioned.next (p : Checked c env k es u) (a : Conditions c st)
    (start : Positioned c st u)
    (run : OpeningRun start.entry env es.length f v)
    (bound : f.length ≤ limit) :
    ∃ w, Checked c env (k + limit + 8) ((es ++ f) ++ compressLeg base s) w ∧
      Destination c st w := by
  have past := p.compute run bound
  have after := start.anchor.after run.resume
  have pc : v.rip = base + 144#64 := run.pc.trans start.link
  have dest : v.regs.get .r14 = (buffers s size).dest :=
    (run.result.saved 4).trans start.dest
  have y : v.regs.get .r15 = (buffers s size).y :=
    (run.result.saved 5).trans start.y
  have poly : v.regs.get .r13 = (buffers s size).poly.base :=
    (run.result.saved 3).trans start.poly
  obtain ⟨w,turn⟩ :=
    launch_compress env (es ++ f).length run.idle start.entry.call.fit after pc a.compressPC dest y poly
  have next := past.step turn.run (by change 3 ≤ 8;decide)
  rw [after.stack] at next
  have fit := turn.call.ready
  have eq : readPoint (Crypto.X86_64.byteView w.mem) (buffers s size).point.base = readPoint (Crypto.X86_64.byteView v.mem) (buffers s size).point.base :=
    G1Fft.same_point fit.point_valid rfl
      (fun p hit => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (fit.point_inside p hit)))
  have val : BatchInverse.residue (Crypto.X86_64.byteView w.mem) (buffers s size).value.base =
      BatchInverse.residue (Crypto.X86_64.byteView v.mem) (buffers s size).value.base :=
    BatchInverse.scalar_same (a := (buffers s size).value) fit.value_valid rfl
      (fun p hit => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (fit.value_inside p hit)))
  refine ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,turn.y,turn.poly,?_,?_⟩
  · rw [eq];exact run.value.valid
  · have result := run.value.equation
    change reference size st (source s) (inputZ s) = _ at result
    simp only [packet,eq,← ExtendedCells.serialized,val] at result ⊢
    exact result

#print axioms Positioned.next

end Crypto.Kzg.ComputeKzgProof.X86_64
