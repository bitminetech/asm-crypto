import Proofs.KzgComputeCellsAndKzgProofs.ARMMount
import Proofs.KzgFk20.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

open Crypto.Baseline (Address Region BorrowScope CallAccess)
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Arm64 (State)
open Crypto.Kzg.Fk20.ARM64 (Session request layoutAt)
open Crypto.Kzg.BatchInverse (Stack)

variable {rom : Region → Prop}
variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size} {st : TrustedSetup} {w : Session} {b : Bool}


open Crypto.Kzg.Fk20.ARM64.Session (Installed Protected Boundary Admission Initial borrow)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Kzg.Fft (Canonical)

namespace Library
variable (lib : Library c st) (h : AtCall c u) (args : Fk20Args base s u size)
  (intact : Intact c u) (coeff : Canonical (buffers s size).poly u.mem 4096)

include args in
theorem start : (lib.world h.fit).Initial false (borrow (retained c) (lib.world h.fit) u) := by
  let w := lib.world h.fit
  have q : Site c w := lib.site h.fit
  have installed : Installed (retained c) w false u := lib.loaded _ u h.fixed args.stack
  have wrap := (installed.wrapper u (fun _ _ _ _ => rfl)).2
  have route := q.route h.fit
  obtain ⟨req,stk⟩ := q.adapt args
  refine ⟨args.pc,stk,req,h.live,wrap.code,?_,?_⟩
  · intro p hp
    have seen := installed.protected p hp
    exact restrict_byte_read (m := u.mem) seen (h.read p (route.protects p seen))
  · intro p hp
    exact restrict_byte_write (m := u.mem) (sc := w.area (retained c)) hp (h.write p (route.exclusive p hp))

include args intact coeff in
theorem admission : Admission (retained c) (lib.world h.fit) false st u := by
  let w := lib.world h.fit
  have q : Site c w := lib.site h.fit
  have entry := lib.start h args
  have installed : Installed (retained c) w false u := lib.loaded _ u h.fixed args.stack
  refine ⟨installed,⟨intact.setup h.fit lib.setup,coeff⟩,entry,?_⟩
  constructor
  change u.spAligned = true
  simp [Arm64.State.spAligned, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask h.align]

def child (lib : Library c st) (h : AtCall c u) (args : Fk20Args base s u size)
    (intact : Intact c u) (coeff : Canonical (buffers s size).poly u.mem 4096) :
    Crypto.Kzg.Fk20.ARM64.Call (fk20Base base) := by
  let w := lib.world h.fit
  have loaded : Installed (retained c) w false u := lib.loaded _ u h.fixed args.stack
  have held := lib.code h.fit
  refine ⟨u,w,false,retained c,st,rfl,lib.admission h args intact coeff,?_,held⟩
  exact ⟨loaded.separate⟩

end Library
#print axioms Library.child

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
