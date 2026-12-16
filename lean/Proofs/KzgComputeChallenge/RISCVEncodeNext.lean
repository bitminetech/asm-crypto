import Proofs.KzgComputeChallenge.RISCVJourney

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

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

open Crypto.RISCV64.SailPort

def encodeLeg (base : Addr) (s : CPU) : Record := record (encodeTrace base)

theorem Hashing.next {image : HashImage} {load : HashLoad image c} {k : Nat} {es : Record} {xs : Trace}
    {env : Environment rom base s size} {m n : Machine}
    (a : Hashing c u) (past : Progress c env k es m u)
    (run : HashRun (m := m) load a env es.length xs n v) :
    ∃ last w, Advanced image c env (k + hashBound + 8)
      (es ++ record xs ++ encodeLeg base s) last w ∧ Encoding c w := by
  have mid := (past.start image).hash run
  obtain ⟨digest,r,pc,dest,ptr⟩ := resume_hash a run
  obtain ⟨last,w,turn⟩ := launch_encode env (es ++ record xs).length
    (env.board.of_system mid.system) mid.state run.idle a.call.fit r pc ptr dest
  have after := mid.step turn.run (by change 5 ≤ 8;decide)
  exact ⟨last,w,after,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.kept.digest turn.call digest,a.parsed,a.valid⟩

#print axioms Hashing.next
end Crypto.Kzg.ComputeChallenge.RISCV64
