import Proofs.KzgComputeChallenge.ARMHashBytes

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}


structure Hashing (c : Invocation rom base s size) (v : State) : Prop where
  call : AtCall c v
  args : HashArgs base s v size
  intact : Intact c v
  header : v.mem.read64 (buffers s size).transcript.base = 131240#64
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 140#64
  blob : v.readReg64 .x19 = (buffers s size).input.base
  commitment : v.readReg64 .x20 = (buffers s size).commit.base
  dest : v.readReg64 .x22 = (buffers s size).output.base
  point : v.readReg64 .x24 = (buffers s size).point.base
  parsed : codeFor s = 0
  valid : pointCode s = 0

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

def hashLeg (base : Word) (s : State) (size : Nat) : Record :=
  record (hashTrace base (localStack s) (buffers s size).transcript.base)

theorem AcceptedOrRejected.hash {env : Environment rom base s size} {k : Nat} {es : Record}
    {fpcr : BitVec 32}
    (past : Progress c env fpcr k es u) (start : AcceptedOrRejected c u)
    (valid : pointCode s = 0) :
    ∃ v, Progress c env fpcr (k + 16) (es ++ hashLeg base s size) v ∧ Hashing c v := by
  have pc := start.site
  rw [if_pos valid] at pc
  obtain ⟨v,turn⟩ := launch_hash env es.length
    start.idle start.fit start.resume pc start.blob start.commitment start.point start.dest
  have after := past.step turn.run (by change 8 ≤ 16;decide)
  rw [start.resume.stack] at after
  exact ⟨v,after,turn.call,turn.args,turn.intact,turn.header,turn.anchor,turn.link,
    turn.blob,turn.commitment,turn.dest,turn.point,start.parsed,valid⟩

#print axioms AcceptedOrRejected.hash
end Crypto.Kzg.ComputeChallenge.ARM64
