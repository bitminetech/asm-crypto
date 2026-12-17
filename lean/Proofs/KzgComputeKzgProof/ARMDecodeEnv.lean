import Proofs.KzgComputeKzgProof.ARMBridge
import Proofs.KzgComputeKzgProof.ARMDecodePairRaw
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}


structure Decoding (c : Invocation rom base s size) (u : State) : Prop where
  call : AtCall c u
  args : DecodeArgs base s u size
  before : Intact c u
  loaded : DecodeLoaded c

namespace Decoding
variable (e : Decoding c u)

def caller : Crypto.Kzg.FrFromBytes.ARM64.Invocation (decodeBase base) :=
  decodeCaller e.loaded e.call e.args

include e in
theorem route : Delegated (scope rom base s size) (Crypto.Kzg.FrFromBytes.ARM64.scope (decodeBase base) u) :=
  decode_route e.loaded e.call e.args

include e in
theorem intact (keeps : ∀ p, (scope rom base s size).protected p →
    ¬(Crypto.Kzg.FrFromBytes.ARM64.scope (decodeBase base) u).exclusive p → v.mem.cells p = u.mem.cells p) : Intact c v := by
  constructor
  · intro p hit
    exact (keeps p (.inl hit) (fun own =>
      c.mapping.apart p hit (e.route.exclusive p own))).trans (e.before.shared p hit)
  · intro p hit
    have localHit := saves_inside c p hit
    have st := c.local_inside p localHit
    refine (keeps p (.inr (.inl st)) ?_).trans (e.before.saved p hit)
    rintro (stack|out)
    · exact decode_separate e.call p ⟨stack,localHit⟩
    · rw [(decode_regions e.args).2] at out
      exact c.mapping.stackStorage p ⟨st,e.call.ready.scalar_inside p out⟩

def context (env : Environment rom base s size) (tick : Nat) : e.caller.Environment :=
  Crypto.Kzg.ComputeCells.ARM64.nested env tick e.route

end Decoding
#print axioms Decoding.route

end Crypto.Kzg.ComputeKzgProof.ARM64
