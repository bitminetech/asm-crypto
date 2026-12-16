import Proofs.KzgComputeChallenge.ARMValidateRun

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


structure Validating (c : Invocation rom base s size) (v : State) : Prop where
  call : AtCall c v
  args : ValidateArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.readReg64 .lr = base + 104#64
  blob : v.readReg64 .x19 = (buffers s size).input.base
  commitment : v.readReg64 .x20 = (buffers s size).commit.base
  dest : v.readReg64 .x22 = (buffers s size).output.base
  point : v.readReg64 .x24 = (buffers s size).point.base
  same : OutputSame c v
  parsed : codeFor s = 0

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

def validateLeg (base : Word) (s : State) : Trace := validateTrace base (localStack s)

theorem Decision.validate {env : Environment rom base s size} {k : Nat} {es : Trace} {fpcr : BitVec 32}
    (past : Checked c env fpcr k es u) (start : Decision c u)
    (parsed : codeFor s = 0) :
    ∃ v, Checked c env fpcr (k + 8) (es ++ validateLeg base s) v ∧ Validating c v := by
  have pc := start.site
  rw [if_pos parsed] at pc
  obtain ⟨v,turn⟩ := launch_validate env es.length
    start.idle start.fit start.resume pc start.blob start.commitment start.poly start.dest
  have after := past.step turn.run (by change 4 ≤ 8; decide)
  rw [start.resume.stack] at after
  exact ⟨v,after,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.blob,turn.commitment,turn.dest,turn.point,turn.kept.same start.same,parsed⟩

theorem Validating.bytes (a : Validating c u) :
    Crypto.BlsG1Uncompress.ARM64.inputBytes u = Crypto.Kzg.ComputeChallenge.ARM64.commitment s := by
  unfold Crypto.BlsG1Uncompress.ARM64.inputBytes
  rw [Crypto.BlsG1Uncompress.ARM64.read_word_bytes,Crypto.BlsG1Uncompress.ARM64.input,a.args.input]
  exact a.intact.commitment_eq

theorem Public.validate (same : Public s t size) (a : Validating c u) (b : Validating d v) :
    Crypto.BlsKeyValidatePoint.ARM64.SamePublic u v :=
  ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
    a.args.input.trans ((congrArg (·.commit.base) same.areas).trans b.args.input.symm),
    a.args.point.trans ((congrArg (·.point.base) same.areas).trans b.args.point.symm),
    a.link.trans b.link.symm,a.bytes.trans (same.key.trans b.bytes.symm)⟩

theorem validation_pair (same : Public s t size) (a : Validating c u) (b : Validating d v)
    (left : ValidationLoad c) (right : ValidationLoad d)
    (env : Environment rom base s size) (alt : Environment rom base t size) (tick : Nat)
    : ∃ events x y, ValidateRun left a.call a.args env tick events x ∧
      ValidateRun right b.call b.args alt tick events y := by
  obtain ⟨x,y,events,p,q,bound,rx,ry,ax,ay⟩ := Crypto.KzgValidateG1.ARM64.validation_pair
    (validationCall left a.call a.args) (validationCall right b.call b.args)
    (validationEnv left a.call a.args env tick) (validationEnv right b.call b.args alt tick)
    (same.validate a b)
  exact ⟨events,x,y,⟨p,rx,bound,ax⟩,⟨q,ry,bound,ay⟩⟩

#print axioms validation_pair
end Crypto.Kzg.ComputeChallenge.ARM64
