import Proofs.KzgComputeKzgProof.RISCVPhases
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

structure Conditions (c : Invocation rom base s size) (st : TrustedSetup) : Prop where
  setup : Setup (buffers s size) st s.mem
  decode : DecodeLoaded c
  opening : OpeningLoaded c
  encode : EncodeLoaded c
  compress : CompressionLoaded c
  window : required ≤ size → CompressionRAM s size

def decodeLeg (base : Addr) (s : CPU) : Trace := decodeTrace base

structure AtDecode (c : Invocation rom base s size) (v : CPU) : Prop where
  entry : Decoding c v
  anchor : Anchor s v
  same : OutputSame c v
  parsed : Parsed (buffers s size) (source s) v.mem
  link : v.reg 1#5 = base + 90#64
  setup : v.reg 9#5 = (buffers s size).settings
  dest : v.reg 21#5 = (buffers s size).dest
  poly : v.reg 23#5 = (buffers s size).poly.base
  y : v.reg 22#5 = (buffers s size).y
  scalar : v.reg 24#5 = (buffers s size).scalar.base

theorem Decision.proceed (p : Checked c env k es m u) (a : Conditions c st)
    (start : Decision c u) (ok : codeFor s = 0) :
    ∃ new w, Checked c env (k + 8) (es ++ decodeLeg base s) new w ∧ AtDecode c w := by
  have pc : u.pc = base + 74#64 := by rw [start.site,if_pos ok]
  obtain ⟨new,w,turn⟩ :=
    launch_decode env es.length (env.board.of_system p.system) p.state start.idle start.fit start.resume pc start.setup start.dest start.poly start.z start.y
  have next := p.step turn.run (by change 5 ≤ 8;decide)
  refine ⟨_,_,next,⟨turn.call,turn.args,turn.intact,a.decode⟩,turn.anchor,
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

def pointCode (s : CPU) : BitVec 64 :=
  fieldCode (EthLib.Cryptography.Kzg.bytesToBlsField (inputZ s))

def pointLeg (base : Addr) (s : CPU) := pointTrace base

structure ScalarDecision (c : Invocation rom base s size) (v : CPU) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.pc = base + (if pointCode s = 0 then 92#64 else 136#64)
  status : v.reg 10#5 = pointCode s
  setup : v.reg 9#5 = (buffers s size).settings
  dest : v.reg 21#5 = (buffers s size).dest
  poly : v.reg 23#5 = (buffers s size).poly.base
  y : v.reg 22#5 = (buffers s size).y
  scalar : v.reg 24#5 = (buffers s size).scalar.base
  parsed : Parsed (buffers s size) (source s) v.mem
  accepted : pointCode s = 0 → Decoded (buffers s size) (inputZ s) v.mem

theorem ScalarDecision.failed (p : ScalarDecision c u) (bad : pointCode s ≠ 0) :
    Restoring c st u 136 := by
  refine ⟨p.idle.toIntact,p.resume,?_,.inl rfl,?_,fun _ => p.same⟩
  · rw [p.site,if_neg bad]
  · rw [answer,p.status,if_neg bad]
    obtain ⟨ten,err,h⟩ := field_bad bad
    exact (rejected_z p.fit p.parsed.value h).trans (congrArg (fun x => (x,none)) ten.symm)

#print axioms Decision.proceed

end Crypto.Kzg.ComputeKzgProof.RISCV64
