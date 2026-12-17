import Proofs.KzgComputeKzgProof.X86Bridge
import Proofs.KzgComputeKzgProof.X86EncodePairRaw
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}


structure Writing (c : Invocation rom profile base s size) (u : Cpu) : Prop where
  call : AtCall c u
  args : EncodeArgs base s u size
  before : Intact c u
  loaded : EncodeLoaded c

namespace Writing
variable (e : Writing c u)

def caller : Crypto.Kzg.FrToBytes.X86_64.Invocation (encodeBase base) :=
  encodeCaller e.loaded e.call e.args

include e in
theorem route : Delegated (scope rom profile base s size) (Crypto.Kzg.FrToBytes.X86_64.scope (encodeBase base) u) :=
  encode_route e.loaded e.call e.args

include e in
theorem intact (keeps : ∀ p, (scope rom profile base s size).protected p →
    ¬(Crypto.Kzg.FrToBytes.X86_64.scope (encodeBase base) u).exclusive p → v.mem.read p = u.mem.read p) : Intact c v := by
  constructor
  · intro p hit
    exact (keeps p (.inl hit) (fun own =>
      c.mapping.apart p hit (e.route.exclusive p own))).trans (e.before.shared p hit)
  · intro p hit
    have localHit := saves_inside c p hit
    have st := c.local_inside p localHit
    refine (keeps p (.inr (.inl st)) ?_).trans (e.before.saved p hit)
    rintro (stack|out)
    · exact encode_separate e.call p ⟨stack,localHit⟩
    · rw [(encode_regions e.args).2] at out
      exact c.mapping.stackAnswer p ⟨st,out⟩

def context (env : Environment c) (tick : Nat) : e.caller.Environment :=
  Crypto.Kzg.ComputeCells.X86_64.nested env tick e.route

end Writing
#print axioms Writing.route

end Crypto.Kzg.ComputeKzgProof.X86_64
