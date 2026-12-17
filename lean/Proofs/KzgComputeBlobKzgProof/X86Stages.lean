import Proofs.KzgComputeBlobKzgProof.X86ToChallenge
import Proofs.KzgComputeBlobKzgProof.X86Failures
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es : Record} {f : Trace} {image : HashImage}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

structure Conditions (image : HashImage) (c : Invocation rom profile base s size) (st : TrustedSetup) : Prop where
  setup : Setup (buffers s size) st (Crypto.X86_64.byteView s.mem)
  validate : ValidationLoad c
  hash : HashLoad image c
  opening : OpeningLoaded c
  validatePC : X86.canonical (validateBase base) = true
  openingPC : X86.canonical (openingBase base) = true
  compressPC : X86.canonical (compressBase base) = true
  hashPC : X86.canonical (hashBase base) = true
  baseline : profile = .baseline → CompressionLoaded c
  adx : profile = .sha → ADX.CompressionLoaded c

def openingLeg (base : Val) (s : Cpu) : Trace := openingTrace base (s.regs.get .rsp - 56#64)

structure Positioned (image : HashImage) (c : Invocation rom profile base s size) (st : TrustedSetup) (v : Cpu) : Prop where
  entry : Opening c st v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 177#64
  dest : v.regs.get .r14 = (buffers s size).dest
  poly : v.regs.get .r13 = (buffers s size).poly.base

theorem Hashing.proceed (p : Checked image c env k es u) (a : Conditions image c st)
    (start : Hashing c u)
    (run : HashRun a.hash start env es.length f v) :
    ∃ w, Checked image c env (k + hashBound + 8) (es ++ record f ++ record (openingLeg base s)) w ∧ Positioned image c st w := by
  have past := p.hash run
  obtain ⟨decoded,back,pc,setup,dest,poly⟩ := resume_hash start run
  obtain ⟨w,turn⟩ :=
    launch_opening env (es ++ record f).length run.idle start.call.fit back pc a.openingPC setup dest poly
  have next := past.step turn.run (by change 7 ≤ 8;decide)
  rw [back.stack] at next
  have fit := turn.call.ready
  refine ⟨_,next,⟨turn.call,turn.args,turn.intact,a.opening,
    turn.intact.setup a.setup,?_,?_⟩,turn.anchor,turn.link,turn.dest,turn.poly⟩
  · apply run.unchanged.1.keep fit
    exact fun p hp => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (fit.poly_inside p hp))
  · apply decoded.keep fit
    exact fun p hp => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (fit.scalar_inside p hp))

def compressLeg (base : Val) (s : Cpu) : Trace := compressTrace base (s.regs.get .rsp - 56#64)

structure Destination (image : HashImage) (c : Invocation rom profile base s size) (st : TrustedSetup) (v : Cpu) : Prop where
  call : AtCall c v
  args : CompressArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 192#64
  poly : v.regs.get .r13 = (buffers s size).poly.base
  valid : Crypto.BlsG1Neg.Valid (readPoint (Crypto.X86_64.byteView v.mem) (buffers s size).point.base)
  value : reference size st (source s) (commitmentBytes s) =
    (0,some ⟨Crypto.BlsG1Compress.reference (readPoint (Crypto.X86_64.byteView v.mem) (buffers s size).point.base)⟩)

theorem Positioned.next (p : Checked image c env k es u) (a : Conditions image c st)
    (start : Positioned image c st u)
    (run : OpeningRun start.entry env es.length f v)
    (bound : f.length ≤ limit) :
    ∃ w, Checked image c env (k + limit + 8) ((es ++ record f) ++ record (compressLeg base s)) w ∧
      Destination image c st w := by
  have past := p.compute run bound
  have after := start.anchor.after run.resume
  have pc : v.rip = base + 177#64 := run.pc.trans start.link
  have dest : v.regs.get .r14 = (buffers s size).dest :=
    (run.result.saved 4).trans start.dest
  have poly : v.regs.get .r13 = (buffers s size).poly.base :=
    (run.result.saved 3).trans start.poly
  obtain ⟨w,turn⟩ :=
    launch_compress env (es ++ record f).length run.idle start.entry.call.fit after pc a.compressPC dest poly
  have next := past.step turn.run (by change 3 ≤ 8;decide)
  rw [after.stack] at next
  have fit := turn.call.ready
  have eq : readPoint (Crypto.X86_64.byteView w.mem) (buffers s size).point.base = readPoint (Crypto.X86_64.byteView v.mem) (buffers s size).point.base :=
    G1Fft.same_point fit.point_valid rfl
      (fun p hit => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (fit.point_inside p hit)))
  refine ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,turn.poly,?_,?_⟩
  · rw [eq];exact run.value.valid
  · rw [eq];exact run.value.equation

#print axioms Positioned.next

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
