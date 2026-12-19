import Proofs.BlsSign.ARMParser
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (key secretOut)
open Crypto.BlsSkToPk (accepted_iff)

open Crypto.BlsSecretKey.ARM64 (image path native_trace trace_observations observations)

def parserBase (base : Address) := base + BitVec.ofInt 64 CallSite.secret.delta

structure Installed (base : Address) (s : State) : Prop where
  access : ParserAccess s
  loaded : (image (parserBase base)).CodeLoaded s.mem

def Native (base : Address) (s : State) (e : List InstructionObservation) (t : State) : Prop :=
  Crypto.Poly1305.ARM64.Replay (image (parserBase base)) s (path (accepted (key s))) e t

def parserEvents (base : Address) (l : Layout) (a : State) :=
  observations (accepted (inputKey l a)) (parserBase base) (a.sp-128#64) l.key
    (a.sp-128#64) (base+60#64)

theorem Installed.run (v : Space l a.sp 3136) (p : Launched l msg base a s) (r : Installed base s) :
    Native base s (parserEvents base l a) (secretOut s) ∧ Parsed l msg base a (secretOut s) := by
  have h := r.access
  have pc : s.pc = parserBase base := p.pc
  obtain ⟨e,path⟩ := native_trace pc p.live r.loaded h.input h.constant h.literal h.writable
    (accepted (key s)) (accepted_iff _)
  have obs := path.decoded_events.trans (trace_observations s pc h.input h.constant h.literal
    h.writable (accepted (key s)) (accepted_iff _))
  rw [p.stack,p.ptr,p.scalar,p.link,p.key v] at obs
  rw [← show e = parserEvents base l a from obs]
  exact ⟨path,p.parse v h⟩

theorem Native.length {e : List InstructionObservation} (h : Native base s e t) : e.length ≤ 22 := by
  unfold Native at h
  rw [h.event_count]
  cases accepted (key s) <;> decide +kernel

#print axioms Installed.run
#print axioms Native.length

end Crypto.BlsSign.ARM64.Stages
