import Proofs.KzgComputeCellsAndKzgProofs.X86Admission
import Proofs.KzgFk20.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

open Crypto.Baseline (Address Region BorrowScope CallAccess)
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Kzg (TrustedSetup)
open X86 (Cpu Val canonical)
open Crypto.Kzg.Fk20.X86_64 (Session request layoutAt)
open Crypto.Kzg.BatchInverse (Stack)

variable {rom : Region → Prop}
variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size} {st : TrustedSetup} {w : Session} {b : Bool}


namespace Library
variable {lib : Library c st} {h : AtCall c u}
theorem recover (lib : Library c st) (h : AtCall c u)
    (done : Session.Outcome (retained c) (lib.world h.fit) st u v)
    (before : Intact c u) : Intact c v := by
  have same (p : Address) (hp : ((lib.world h.fit).area (retained c)).shared p) :
      v.mem.read p = u.mem.read p :=
    Crypto.ARM64.Imported.read8_of_cell _ (done.frame p hp)
  constructor
  · exact fun p hit => (same p ((lib.site h.fit).kept p hit)).trans (before.shared p hit)
  · intro p hit
    exact (same p (.inr ⟨localFrame s,.inr (.inr (.inl rfl)),saves_inside c p hit⟩)).trans
      (before.saved p hit)

theorem resume (lib : Library c st) (h : AtCall c u)
    (done : Session.Outcome (retained c) (lib.world h.fit) st u v) : Resume s u v := by
  refine ⟨?_,done.live,done.platform⟩
  rw [done.stack,h.stack,localStack]
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl
end Library
#print axioms Library.resume
#print axioms Library.recover

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
