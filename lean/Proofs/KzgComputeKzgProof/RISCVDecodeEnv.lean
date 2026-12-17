import Proofs.BlsSkToPk.RISCVChildRun
import Proofs.KzgComputeKzgProof.RISCVBridge
import Proofs.KzgComputeKzgProof.RISCVDecodePairRaw
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size}


structure Decoding (c : Invocation rom base s size) (u : CPU) : Prop where
  call : AtCall c u
  args : DecodeArgs base s u size
  before : Intact c u
  loaded : DecodeLoaded c

namespace Decoding
variable (e : Decoding c u)

def caller : Crypto.Kzg.FrFromBytes.RISCV64.Invocation (decodeBase base) :=
  decodeCaller e.loaded e.call e.args

include e in
theorem route : Delegated (scope rom base s size) (Crypto.Kzg.FrFromBytes.RISCV64.scope (decodeBase base) u) :=
  decode_route e.loaded e.call e.args

include e in
theorem intact (keeps : ∀ p, (scope rom base s size).protected p →
    ¬(Crypto.Kzg.FrFromBytes.RISCV64.scope (decodeBase base) u).exclusive p → v.mem.cells p = u.mem.cells p) : Intact c v := by
  constructor
  · intro p hit
    exact (keeps p (.inl hit) (fun own =>
      c.mapping.apart p hit (e.route.exclusive p own))).trans (e.before.shared p hit)
  · intro p hit
    have localHit := saves_inside c p hit
    have st := c.local_inside p localHit
    refine (keeps p (.inr (.inl st)) ?_).trans (e.before.saved p hit)
    rintro (out|stack)
    · rw [(decode_regions e.args).2] at out
      exact c.mapping.stackStorage p ⟨st,e.call.ready.scalar_inside p out⟩
    · exact decode_separate e.call p ⟨stack,localHit⟩

open Crypto.BlsSkToPk.RISCV64 (shifted restrictSchedule)

def context (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u) : e.caller.Environment where
  schedule := restrictSchedule (shifted env.schedule tick) e.route.protects
  event i := env.event (tick + i)
  permitted i z := Crypto.Kzg.ComputeCells.RISCV64.restrict_event e.route (env.permitted (tick + i) z)
  machine := m
  board := board
  initial := state
  placement := (e.loaded u e.call.fixed e.args.pc).placement
  executable i k z hx := by
    apply Eq.trans _ hx
    apply Crypto.ARM64.Imported.canExec_cells_eq
    intro j hj
    exact (env.schedule.preserves (tick + k) z _ (e.route.shared _ (.inl ⟨i,
      Crypto.ARM64.Imported.caller_region_contains_offset _ (e.caller.imageValid i) j hj⟩))).symm
  ram p hit := env.ram p (e.route.protects p hit)

end Decoding
#print axioms Decoding.route

end Crypto.Kzg.ComputeKzgProof.RISCV64
