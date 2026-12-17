import Proofs.KzgComputeKzgProof.ARMPhases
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

structure Conditions (c : Invocation rom base s size) (st : TrustedSetup) : Prop where
  setup : Setup (buffers s size) st s.mem
  decode : DecodeLoaded c
  opening : OpeningLoaded c
  encode : EncodeLoaded c
  compress : CompressionLoaded c

def decodeLeg (base : Word) (s : State) : Trace := decodeTrace base (localStack s)

structure AtDecode (c : Invocation rom base s size) (v : State) : Prop where
  entry : Decoding c v
  anchor : Anchor s v
  same : OutputSame c v
  parsed : Parsed (buffers s size) (source s) v.mem
  link : v.readReg64 .lr = base + 112#64
  setup : v.readReg64 .x19 = (buffers s size).settings
  dest : v.readReg64 .x23 = (buffers s size).dest
  poly : v.readReg64 .x25 = (buffers s size).poly.base
  y : v.readReg64 .x24 = (buffers s size).y
  scalar : v.readReg64 .x26 = (buffers s size).scalar.base

theorem Decision.proceed (p : Checked c env fpcr k es u) (a : Conditions c st)
    (start : Decision c u) (ok : codeFor s = 0) :
    ∃ w, Checked c env fpcr (k + 8) (es ++ decodeLeg base s) w ∧ AtDecode c w := by
  have pc : u.pc = base + 96#64 := by rw [start.site,if_pos ok]
  obtain ⟨w,turn⟩ :=
    launch_decode env es.length start.idle start.fit start.resume pc start.setup start.dest start.poly start.z start.y
  have next := p.step turn.run (by change 4 ≤ 8;decide)
  rw [start.resume.stack] at next
  refine ⟨_,next,⟨turn.call,turn.args,turn.intact,a.decode⟩,turn.anchor,
    turn.kept.same start.same,?_,turn.link,turn.setup,turn.dest,turn.poly,turn.y,turn.scalar⟩
  apply (start.accepted ok).keep turn.call.ready
  exact fun p hit => (turn.kept.scratch p (turn.call.ready.poly_inside p hit))

def fieldCode {α β : Type} : Except α β → BitVec 64
  | .ok _ => 0
  | .error _ => 10

theorem field_bad {α β : Type} {x : Except α β} (h : fieldCode x ≠ 0) :
    fieldCode x = 10 ∧ ∃ err, x = .error err := by
  cases x with
  | ok b => exact False.elim (h rfl)
  | error e => exact ⟨rfl,e,rfl⟩

def pointCode (s : State) : BitVec 64 :=
  fieldCode (EthLib.Cryptography.Kzg.bytesToBlsField (inputZ s))

def pointLeg (base : Word) (s : State) := pointTrace base (localStack s) (pointCode s)

structure ScalarDecision (c : Invocation rom base s size) (v : State) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.pc = base + (if pointCode s = 0 then 116#64 else 172#64)
  status : v.readReg64 .x0 = pointCode s
  setup : v.readReg64 .x19 = (buffers s size).settings
  dest : v.readReg64 .x23 = (buffers s size).dest
  poly : v.readReg64 .x25 = (buffers s size).poly.base
  y : v.readReg64 .x24 = (buffers s size).y
  scalar : v.readReg64 .x26 = (buffers s size).scalar.base
  parsed : Parsed (buffers s size) (source s) v.mem
  accepted : pointCode s = 0 → Decoded (buffers s size) (inputZ s) v.mem

theorem ScalarDecision.failed (p : ScalarDecision c u) (bad : pointCode s ≠ 0) :
    Restoring c st u 172 := by
  refine ⟨p.idle.toIntact,p.resume,?_,.inl rfl,?_,fun _ => p.same⟩
  · rw [p.site,if_neg bad]
  · rw [answer,p.status,if_neg bad]
    obtain ⟨ten,err,h⟩ := field_bad bad
    exact (rejected_z p.fit p.parsed.value h).trans (congrArg (fun x => (x,none)) ten.symm)

#print axioms Decision.proceed

end Crypto.Kzg.ComputeKzgProof.ARM64
