import Proofs.KzgComputeChallenge.X86EncodeAdmission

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

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

structure Encoding (c : Invocation rom profile base s size) (u : Cpu) : Prop where
  call : AtCall c u
  args : EncodeArgs base s u size
  intact : Intact c u
  anchor : Anchor s u
  link : u.mem.readSize .q (u.regs.get .rsp) = base + 144#64
  digest : Digest s u size
  parsed : codeFor s = 0
  valid : pointCode s = 0

theorem Preserved.digest (kept : Preserved c u v) (h : AtCall c v) (old : Digest s u size) :
    Digest s v size := by
  unfold Digest
  rw [Crypto.Kzg.BlobToPoly.X86_64.read_limbs_same (m := v.mem) (n := u.mem) h.ready.digest_valid
    (by change 32 ≤ 32;decide) (fun p hp => kept.scratch p (h.ready.digest_inside p hp))]
  exact old

abbrev EncodeRun (load : EncodeLoad c) (a : Encoding c u)
    (env : Environment c) (tick : Nat) :=
  Crypto.Kzg.FrToBytes.X86_64.Nested.Run (parent := scope rom profile base s size) (encodeInput load a.call a.args)
    env tick

theorem encoding_pair (same : Public s t size) (a : Encoding c u) (b : Encoding d v)
    (left : EncodeLoad c) (right : EncodeLoad d)
    (env : Environment c) (alt : Environment d) (tick : Nat)
    : ∃ events x y, EncodeRun left a env tick events x ∧
      EncodeRun right b alt tick events y := by
  have eq : Crypto.Kzg.FrToBytes.X86_64.SamePublic (encodeInput left a.call a.args) (encodeInput right b.call b.args) :=
    ⟨a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
     a.args.input.trans ((congrArg (·.digest.base) same.areas).trans b.args.input.symm),
     a.args.dest.trans ((congrArg (·.output.base) same.areas).trans b.args.dest.symm),
     a.link.trans b.link.symm⟩
  have l := a.args.delegate a.call left.covered
  have r := b.args.delegate b.call right.covered
  obtain ⟨esl,x,pl⟩ := Crypto.Kzg.FrToBytes.X86_64.Nested.run (parent := scope rom profile base s size)
    (encodeInput left a.call a.args) env tick l.protects l.exclusive
  obtain ⟨esr,y,pr⟩ := Crypto.Kzg.FrToBytes.X86_64.Nested.run (parent := scope rom profile base t size)
    (encodeInput right b.call b.args) alt tick r.protects r.exclusive
  have trace := Crypto.Kzg.FrToBytes.X86_64.Nested.public_events eq pl.fixed pr.fixed
  subst esr
  exact ⟨esl,x,y,pl,pr⟩

#print axioms encoding_pair
end Crypto.Kzg.ComputeChallenge.X86_64
