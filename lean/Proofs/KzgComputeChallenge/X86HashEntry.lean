import Proofs.KzgComputeChallenge.X86HashBytes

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


structure Hashing (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  call : AtCall c v
  args : HashArgs base s v size
  intact : Intact c v
  header : v.mem.readSize .q (buffers s size).transcript.base = 131240#64
  anchor : Anchor s v
  link : v.mem.readSize .q (v.regs.get .rsp) = base + 128#64
  blob : v.regs.get .rbx = (buffers s size).input.base
  commitment : v.regs.get .rbp = (buffers s size).commit.base
  dest : v.regs.get .r13 = (buffers s size).output.base
  poly : v.regs.get .r14 = (buffers s size).poly.base
  parsed : codeFor s = 0
  valid : pointCode s = 0

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

def hashLeg (base : Val) (s : Cpu) (size : Nat) : Record :=
  record (hashTrace base (s.regs.get .rsp - 56#64) (buffers s size).transcript.base)

theorem AcceptedOrRejected.hash {env : Environment c} {k : Nat} {es : Record}

    (past : Progress c env k es u) (start : AcceptedOrRejected c u)
    (target : X86.canonical (hashBase base) = true) (valid : pointCode s = 0) :
    ∃ v, Progress c env (k + 16) (es ++ hashLeg base s size) v ∧ Hashing c v := by
  have pc := start.site
  rw [if_pos valid] at pc
  obtain ⟨v,turn⟩ := launch_hash env es.length target
    start.idle start.fit start.resume pc start.blob start.commitment start.poly start.dest
  have after := past.step turn.run (by change 6 ≤ 16;decide)
  rw [start.resume.stack] at after
  exact ⟨v,after,turn.call,turn.args,turn.intact,turn.header,turn.anchor,turn.link,
    turn.blob,turn.commitment,turn.dest,turn.poly,start.parsed,valid⟩

#print axioms AcceptedOrRejected.hash
end Crypto.Kzg.ComputeChallenge.X86_64
