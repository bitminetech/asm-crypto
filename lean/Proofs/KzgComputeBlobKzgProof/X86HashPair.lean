import Proofs.KzgComputeChallenge.X86HashOuter
import Proofs.KzgComputeBlobKzgProof.X86HashAdmission

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

variable {image : HashImage}
open Crypto.Baseline (CallAccess)

def widenChallenge {parent child : BorrowScope} (h : Delegated parent child) :
    Crypto.Kzg.ComputeChallenge.Delegated parent child := ⟨h.shared,h.exclusive⟩

theorem Public.hash (same : Public s t size) (a : Hashing c u) (b : Hashing d v)
    (left : HashLoad image c) (right : HashLoad image d) :
    Crypto.Kzg.Challenge.X86_64.SamePublic (hashInput left a) (hashInput right b) :=
  ⟨a.args.digest.trans ((congrArg (·.scalar.base) same.areas).trans b.args.digest.symm),
   a.args.input.trans ((congrArg (·.input.base) same.areas).trans b.args.input.symm),
   a.args.key.trans ((congrArg (·.encoded.base) same.areas).trans b.args.key.symm),
   a.args.work.trans ((congrArg (·.transcript.base) same.areas).trans b.args.work.symm),
   a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
   a.link.trans b.link.symm⟩

def hashEnv (load : HashLoad image c) (a : Hashing c u) (env : Environment c) (tick : Nat) :=
  Crypto.Kzg.ComputeCells.X86_64.nested env tick (show Delegated (scope rom profile base s size) (scope rom profile base s size) from
    ⟨fun _ hit => .inl hit,fun _ hit => hit⟩)

structure HashRun (load : HashLoad image c) (a : Hashing c u)
    (env : Environment c) (tick : Nat) (events : Trace) (out : Cpu) : Prop where
  path : Crypto.Kzg.Challenge.X86_64.WideExecution (c := hashInput load a) (hashEnv load a env tick) events out
  result : Crypto.Kzg.Challenge.X86_64.Result (hashInput load a) out
  bound : events.length ≤ Crypto.Kzg.Challenge.X86_64.stepBound
  keeps : ∀ p, (scope rom profile base s size).protected p → ¬(Crypto.Kzg.Challenge.X86_64.scope image (hashBase base) u).exclusive p →
    out.mem.read p = u.mem.read p
  allowed : Allowed rom profile base s size events

theorem hash_pair (same : Public s t size) (a : Hashing c u) (b : Hashing d v)
    (left : HashLoad image c) (right : HashLoad image d)
    (env : Environment c) (alt : Environment d)  (tick : Nat) :
    ∃ events x y, HashRun left a env tick events x ∧ HashRun right b alt tick events y := by
  obtain ⟨l,esl,tl,pl,bl,rl,kl,al⟩ :=
    Crypto.Kzg.Challenge.X86_64.wide_call (hashInput left a) (widenChallenge (a.args.delegate a.call left.covered))
      (hashEnv left a env tick)
  obtain ⟨r,esr,tr,pr,br,rr,kr,ar⟩ :=
    Crypto.Kzg.Challenge.X86_64.wide_call (hashInput right b) (widenChallenge (b.args.delegate b.call right.covered))
      (hashEnv right b alt tick)
  have eq := Crypto.Kzg.Challenge.X86_64.trace_public (same.hash a b left right) tl tr
  subst esr
  exact ⟨esl,l,r,⟨pl,rl,bl,kl,al⟩,⟨pr,rr,br,kr,ar⟩⟩

#print axioms hash_pair
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
