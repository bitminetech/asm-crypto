import Proofs.KzgComputeChallenge.RISCVHashCompose
import Proofs.KzgComputeBlobKzgProof.RISCVHashPair

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

open Crypto.RISCV64.SailPort
open Crypto.Kzg.Challenge.RISCV64 (Ambient OuterResult WideExecution stepBound wide_call)
variable {image : HashImage} {m n : Machine}

def hashEnv (load : HashLoad image c) (a : Hashing c u) (env : Environment rom base s size)
    (tick : Nat) (board : ScalarBoard m) (initial : StateAgrees m u) :
    Ambient (hashInput load a) (scope rom base s size) where
  wide := ⟨(a.args.delegate a.call load.covered).shared,(a.args.delegate a.call load.covered).exclusive⟩
  source := u
  seen := rfl
  schedule := Crypto.Kzg.ComputeCells.RISCV64.nested env.schedule tick (show Delegated (scope rom base s size) (scope rom base s size)
    from ⟨fun _ hit => .inl hit,fun _ hit => hit⟩)
  machine := m
  board := board
  initial := initial
  placement := hash_placement load a env
  ram := env.ram

structure HashRun {m : Machine} (load : HashLoad image c) (a : Hashing c u)
    (env : Environment rom base s size) (tick : Nat) (events : Trace) (last : Machine) (out : CPU) : Prop where
  board : ScalarBoard m
  initial : StateAgrees m u
  path : WideExecution (hashEnv load a env tick board initial) events (out,last)
  result : Crypto.Kzg.Challenge.RISCV64.Result (hashInput load a)
    (Crypto.BlsFp6Mul.RISCV64.view (Crypto.Kzg.Challenge.RISCV64.scope image (hashBase base) u) out)
  bound : events.length ≤ stepBound
  keeps : ∀ p, (scope rom base s size).protected p → ¬(Crypto.Kzg.Challenge.RISCV64.scope image (hashBase base) u).exclusive p →
    out.mem.cells p = u.mem.cells p
  readable : ∀ p, (scope rom base s size).protected p → Crypto.Kzg.ComputeCells.RISCV64.Readable out.mem u.mem p
  writable : ∀ p, (scope rom base s size).exclusive p → u.mem.canWrite p 1 = true → out.mem.canWrite p 1 = true
  allowed : Allowed rom base s size events

theorem HashRun.agrees {load : HashLoad image c} {a : Hashing c u}
    {env : Environment rom base s size} {events : Trace}
    (run : HashRun (m := m) load a env tick events n v) :
    StateAgrees n v ∧ SystemRegistersAgree m n := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,state,system⟩,_⟩ := run.path
  exact ⟨state,system⟩

theorem hash_pair (same : Public s t size) (a : Hashing c u) (b : Hashing d v)
    (left : HashLoad image c) (right : HashLoad image d)
    (env : Environment rom base s size) (alt : Environment rom base t size) (tick : Nat)
    (bm : ScalarBoard m) (bn : ScalarBoard n) (am : StateAgrees m u) (an : StateAgrees n v) :
    ∃ events f g x y, HashRun (m := m) left a env tick events f x ∧
      HashRun (m := n) right b alt tick events g y := by
  obtain ⟨⟨l,f⟩,esl,tl,pl,bl,rl,al⟩ := wide_call (hashInput left a) (hashEnv left a env tick bm am)
  obtain ⟨⟨r,g⟩,esr,tr,pr,br,rr,ar⟩ := wide_call (hashInput right b) (hashEnv right b alt tick bn an)
  have eq := Crypto.Kzg.Challenge.RISCV64.trace_public (same.hash a b left right) tl tr
  subst esr
  exact ⟨esl,f,g,l,r,⟨bm,am,pl,rl.value,bl,rl.keeps,rl.readable,rl.writable,
    fun e he acc ha => (a.args.delegate a.call left.covered).widen (al e he acc ha)⟩,
    ⟨bn,an,pr,rr.value,br,rr.keeps,rr.readable,rr.writable,
    fun e he acc ha => (b.args.delegate b.call right.covered).widen (ar e he acc ha)⟩⟩

#print axioms hash_pair
end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
