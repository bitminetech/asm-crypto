import Proofs.KzgComputeChallenge.RISCVHashBytes

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

open Crypto.RISCV64.SailPort

structure Hashing (c : Invocation rom base s size) (v : CPU) : Prop where
  call : AtCall c v
  args : HashArgs base s v size
  intact : Intact c v
  header : v.mem.read64 (buffers s size).transcript.base = 131240#64
  anchor : Anchor s v
  link : v.reg 1#5 = base + 130#64
  blob : v.reg 9#5 = (buffers s size).input.base
  commitment : v.reg 18#5 = (buffers s size).commit.base
  dest : v.reg 20#5 = (buffers s size).output.base
  poly : v.reg 21#5 = (buffers s size).poly.base
  parsed : codeFor s = 0
  valid : pointCode s = 0

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

def hashLeg (base : Addr) (s : CPU) (size : Nat) : Record :=
  record (hashTrace base (buffers s size).transcript.base)

theorem AcceptedOrRejected.hash {env : Environment rom base s size} {k : Nat} {es : Record}
    {m : Machine}
    (past : Progress c env k es m u) (start : AcceptedOrRejected c u)
    (valid : pointCode s = 0) :
    ∃ n v, Progress c env (k + 16) (es ++ hashLeg base s size) n v ∧ Hashing c v := by
  have pc := start.site
  rw [if_pos valid] at pc
  obtain ⟨last,v,turn⟩ := launch_hash env es.length (env.board.of_system past.system) past.state
    start.idle start.fit start.resume pc start.blob start.commitment start.poly start.dest
  have after := past.step turn.run (by change 12 ≤ 16;decide)
  exact ⟨last,v,after,turn.call,turn.args,turn.intact,turn.header,turn.anchor,turn.link,
    turn.blob,turn.commitment,turn.dest,turn.poly,start.parsed,valid⟩

#print axioms AcceptedOrRejected.hash
end Crypto.Kzg.ComputeChallenge.RISCV64
