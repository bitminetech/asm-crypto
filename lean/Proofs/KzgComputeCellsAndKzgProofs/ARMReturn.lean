import Proofs.KzgComputeCellsAndKzgProofs.ARMAdmission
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


namespace Library
variable {lib : Library c st} {h : AtCall c u}
theorem recover (lib : Library c st) (h : AtCall c u)
    (done : Session.Outcome (retained c) (lib.world h.fit) st u v)
    (before : Intact c u) : Intact c v := by
  have same (p : Address) (hp : ((lib.world h.fit).area (retained c)).shared p) :
      v.mem.cells p = u.mem.cells p :=
    done.frame p hp
  constructor
  · exact fun p hit => (same p ((lib.site h.fit).kept p hit)).trans (before.shared p hit)
  · intro p hit
    exact (same p (.inr ⟨localFrame s,.inr (.inr rfl),saves_inside c p hit⟩)).trans
      (before.saved p hit)

theorem resume (lib : Library c st) (h : AtCall c u)
    (done : Session.Outcome (retained c) (lib.world h.fit) st u v) : Resume s u v := by
  exact ⟨done.stack.trans h.stack,done.live,done.platform.threadPointer,done.platform.vectors,
    done.platform.fpsr,done.platform.regs 18#5 (by decide)⟩
end Library
#print axioms Library.resume
#print axioms Library.recover

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
