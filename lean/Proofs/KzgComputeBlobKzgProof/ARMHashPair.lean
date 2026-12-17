import Proofs.KzgComputeChallenge.ARMHashOuter
import Proofs.KzgComputeBlobKzgProof.ARMHashAdmission

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

variable {image : HashImage}
open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent BorrowEnvironment)

def widenChallenge {parent child : BorrowScope} (h : Delegated parent child) :
    Crypto.Kzg.ComputeChallenge.Delegated parent child := ⟨h.shared,h.exclusive⟩

theorem Public.hash (same : Public s t size) (a : Hashing c u) (b : Hashing d v)
    (left : HashLoad image c) (right : HashLoad image d) :
    Crypto.Kzg.Challenge.ARM64.SamePublic (hashInput left a).project (hashInput right b).project :=
  ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
   a.link.trans b.link.symm,
   a.args.digest.trans ((congrArg (·.scalar.base) same.areas).trans b.args.digest.symm),
   a.args.input.trans ((congrArg (·.input.base) same.areas).trans b.args.input.symm),
   a.args.key.trans ((congrArg (·.encoded.base) same.areas).trans b.args.key.symm),
   a.args.work.trans ((congrArg (·.transcript.base) same.areas).trans b.args.work.symm)⟩

def hashEnv (load : HashLoad image c) (a : Hashing c u) (env : Environment rom base s size) (tick : Nat) :=
  Crypto.Kzg.ComputeCells.ARM64.nested env tick (show Delegated (scope rom base s size) (scope rom base s size) from
    ⟨fun _ hit => .inl hit,fun _ hit => hit⟩)

structure HashRun (load : HashLoad image c) (a : Hashing c u)
    (env : Environment rom base s size) (fpcr : BitVec 32) (tick : Nat) (events : Trace) (out : State) : Prop where
  path : Crypto.Kzg.Challenge.ARM64.FullSchedule image (hashBase base) (hashEnv load a env tick) fpcr u events ⟨out,fpcr⟩
  result : Crypto.Kzg.Challenge.ARM64.Full.Result (hashInput load a) out
  bound : events.length ≤ Crypto.Kzg.Challenge.ARM64.fullBound image (hashBase base) u
  keeps : ∀ p, (scope rom base s size).protected p → ¬(Crypto.Kzg.Challenge.ARM64.scope image (hashBase base) u).exclusive p →
    out.mem.cells p = u.mem.cells p
  readable : ∀ p, (scope rom base s size).protected p → Crypto.Kzg.ComputeCells.ARM64.Readable out.mem u.mem p
  writable : ∀ p, (scope rom base s size).exclusive p → u.mem.canWrite p 1 = true → out.mem.canWrite p 1 = true
  allowed : Allowed rom base s size events

theorem hash_pair (same : Public s t size) (a : Hashing c u) (b : Hashing d v)
    (left : HashLoad image c) (right : HashLoad image d)
    (env : Environment rom base s size) (alt : Environment rom base t size) (fpcr other : BitVec 32) (tick : Nat) :
    ∃ events x y, HashRun left a env fpcr tick events x ∧ HashRun right b alt other tick events y := by
  obtain ⟨l,esl,tl,pl,bl,rl,kl,readl,writel,al⟩ :=
    Crypto.Kzg.Challenge.ARM64.Full.outer_execute (hashInput left a) (widenChallenge (a.args.delegate a.call left.covered))
      (hashEnv left a env tick) fpcr
  obtain ⟨r,esr,tr,pr,br,rr,kr,readr,writer,ar⟩ :=
    Crypto.Kzg.Challenge.ARM64.Full.outer_execute (hashInput right b) (widenChallenge (b.args.delegate b.call right.covered))
      (hashEnv right b alt tick) other
  have eq := Crypto.Kzg.Challenge.ARM64.trace_public (same.hash a b left right) tl tr
  subst esr
  exact ⟨esl,l,r,⟨pl,rl,bl,kl,readl,writel,al⟩,⟨pr,rr,br,kr,readr,writer,ar⟩⟩

#print axioms hash_pair
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
