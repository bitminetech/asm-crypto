import Proofs.KzgComputeKzgProof.X86Phases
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

structure Conditions (c : Invocation rom profile base s size) (st : TrustedSetup) : Prop where
  setup : Setup (buffers s size) st (Crypto.X86_64.byteView s.mem)
  decode : DecodeLoaded c
  opening : OpeningLoaded c
  encode : EncodeLoaded c
  decodePC : X86.canonical (decodeBase base) = true
  openingPC : X86.canonical (openingBase base) = true
  compressPC : X86.canonical (compressBase base) = true
  encodePC : X86.canonical (encodeBase base) = true
  baseline : profile = .baseline → CompressionLoaded c
  adx : profile = .sha → ADX.CompressionLoaded c

def decodeLeg (base : Val) (s : Cpu) : Trace := decodeTrace base (s.regs.get .rsp - 56#64)

structure AtDecode (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  entry : Decoding c v
  anchor : Anchor s v
  same : OutputSame c v
  parsed : Parsed (buffers s size) (source s) (Crypto.X86_64.byteView v.mem)
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 100#64
  setup : v.regs.get .rbx = (buffers s size).settings
  dest : v.regs.get .r14 = (buffers s size).dest
  poly : v.regs.get .r13 = (buffers s size).poly.base
  y : v.regs.get .r15 = (buffers s size).y

theorem Decision.proceed (p : Checked c env k es u) (a : Conditions c st)
    (start : Decision c u) (ok : codeFor s = 0) :
    ∃ w, Checked c env (k + 8) (es ++ decodeLeg base s) w ∧ AtDecode c w := by
  have pc : u.rip = base + 85#64 := by rw [start.site,if_pos ok]
  obtain ⟨w,turn⟩ :=
    launch_decode env es.length start.idle start.fit start.resume pc a.decodePC start.setup start.dest start.poly start.z start.y
  have next := p.step turn.run (by change 3 ≤ 8;decide)
  rw [start.resume.stack] at next
  refine ⟨_,next,⟨turn.call,turn.args,turn.intact,a.decode⟩,turn.anchor,
    turn.kept.same start.same,?_,turn.link,turn.setup,turn.dest,turn.poly,turn.y⟩
  apply (start.accepted ok).keep turn.call.ready
  exact fun p hit => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (turn.call.ready.poly_inside p hit))

def fieldCode {α β : Type} : Except α β → BitVec 64
  | .ok _ => 0
  | .error _ => 10

theorem field_bad {α β : Type} {x : Except α β} (h : fieldCode x ≠ 0) :
    fieldCode x = 10 ∧ ∃ err, x = .error err := by
  cases x with
  | ok b => exact False.elim (h rfl)
  | error e => exact ⟨rfl,e,rfl⟩

def pointCode (s : Cpu) : BitVec 64 :=
  fieldCode (EthLib.Cryptography.Kzg.bytesToBlsField (inputZ s))

def pointLeg (base : Val) (s : Cpu) := pointTrace base

structure ScalarDecision (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.rip = base + (if pointCode s = 0 then 105#64 else 179#64)
  status : v.regs.get .rax = pointCode s
  setup : v.regs.get .rbx = (buffers s size).settings
  dest : v.regs.get .r14 = (buffers s size).dest
  poly : v.regs.get .r13 = (buffers s size).poly.base
  y : v.regs.get .r15 = (buffers s size).y
  parsed : Parsed (buffers s size) (source s) (Crypto.X86_64.byteView v.mem)
  accepted : pointCode s = 0 → Decoded (buffers s size) (inputZ s) (Crypto.X86_64.byteView v.mem)

theorem ScalarDecision.failed (p : ScalarDecision c u) (bad : pointCode s ≠ 0) :
    Restoring c st u 179 := by
  refine ⟨p.idle.toIntact,p.resume,?_,.inl rfl,?_,fun _ => p.same⟩
  · rw [p.site,if_neg bad]
  · rw [answer,p.status,if_neg bad]
    obtain ⟨ten,err,h⟩ := field_bad bad
    exact (rejected_z p.fit p.parsed.value h).trans (congrArg (fun x => (x,none)) ten.symm)

#print axioms Decision.proceed

end Crypto.Kzg.ComputeKzgProof.X86_64
