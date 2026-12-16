import Proofs.KzgComputeChallenge.X86ValidateRun

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}


structure Validating (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  call : AtCall c v
  args : ValidateArgs base s v size
  intact : Intact c v
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 91#64
  blob : v.regs.get .rbx = (buffers s size).input.base
  commitment : v.regs.get .rbp = (buffers s size).commit.base
  dest : v.regs.get .r13 = (buffers s size).output.base
  poly : v.regs.get .r14 = (buffers s size).poly.base
  same : OutputSame c v
  parsed : codeFor s = 0

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

def validateLeg (base : Val) (s : Cpu) : Trace := validateTrace base (s.regs.get .rsp - 56#64)

theorem Decision.validate {env : Environment c} {k : Nat} {es : Trace}
    (past : Checked c env k es u) (start : Decision c u)
    (target : X86.canonical (validateBase base) = true) (parsed : codeFor s = 0) :
    ∃ v, Checked c env (k + 8) (es ++ validateLeg base s) v ∧ Validating c v := by
  have pc := start.site
  rw [if_pos parsed] at pc
  obtain ⟨v,turn⟩ := launch_validate env es.length target
    start.idle start.fit start.resume pc start.blob start.commitment start.poly start.dest
  have after := past.step turn.run (by change 3 ≤ 8; decide)
  rw [start.resume.stack] at after
  exact ⟨v,after,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.blob,turn.commitment,turn.dest,turn.poly,turn.kept.same start.same,parsed⟩

theorem Validating.bytes (a : Validating c u) :
    Crypto.BlsG1Uncompress.X86_64.callerEncoded u = Crypto.Kzg.ComputeChallenge.X86_64.commitment s := by
  unfold Crypto.BlsG1Uncompress.X86_64.callerEncoded
  rw [a.args.input]
  exact a.intact.commitment_eq

theorem Public.validate (same : Public s t size) (a : Validating c u) (b : Validating d v) :
    Crypto.BlsKeyValidatePoint.X86_64.SamePublic u v :=
  ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
    a.args.input.trans ((congrArg (·.commit.base) same.areas).trans b.args.input.symm),
    a.args.point.trans ((congrArg (·.point.base) same.areas).trans b.args.point.symm),
    a.link.trans b.link.symm,a.bytes.trans (same.key.trans b.bytes.symm)⟩

theorem validation_pair (same : Public s t size) (a : Validating c u) (b : Validating d v)
    (left : ValidationLoad c) (right : ValidationLoad d)
    (env : Environment c) (alt : Environment d) (tick : Nat)
    : ∃ events x y, ValidateRun left a.call a.args env tick events x ∧
      ValidateRun right b.call b.args alt tick events y := by
  obtain ⟨x,y,events,p,q,bound,rx,ry,ax,ay⟩ := Crypto.KzgValidateG1.X86_64.validation_pair
    (validationCall left a.call a.args) (validationCall right b.call b.args)
    (validationEnv left a.call a.args env tick) (validationEnv right b.call b.args alt tick)
    ⟨rfl,same.validate a b⟩
  exact ⟨events,x,y,⟨p,rx,bound,ax⟩,⟨q,ry,bound,ay⟩⟩

#print axioms validation_pair
end Crypto.Kzg.ComputeChallenge.X86_64
