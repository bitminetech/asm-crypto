import Proofs.BlsG1Mul.RISCVStandardAddSaved
import Proofs.BlsG1Mul.RISCVStandardDoubleSaved
import Proofs.BlsG1Mul.RISCVStandardEntryOutput
import Proofs.BlsG1Mul.RISCVStandardAnchorFacts
import Proofs.BlsG1Mul.RISCVStandardAddAnchorFacts

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def prepared (s : CPU) : CPU := s.put 2#5 (s.reg 2#5 - 544#64)

structure EntryChildCode (s : CPU) : Prop where
  double : DoubleCode (doubleAnchor s (prepared s))
  add : AddCode (addAnchor s (prepared s))
  doubleSavedPool : ∀ op, (savedArea s).Disjoint
    (Crypto.BlsG1Double.Standard.RISCV64.poolRegion (doubleAnchor s (prepared s)) op)
  addSavedPool : ∀ op, (savedArea s).Disjoint
    (Crypto.BlsG1Add.Standard.RISCV64.poolRegion (addAnchor s (prepared s)) op)
  addSavedOne : (savedArea s).Disjoint
    (Crypto.BlsG1Add.Standard.RISCV64.oneRegion (addAnchor s (prepared s)))

private theorem prepared_stack (s : CPU) : (prepared s).reg 2#5 = s.reg 2#5 - 544#64 := by
  unfold prepared
  simp [Crypto.RISCV64.reg_put]

theorem captured_code (s : CPU) {events}
    (path : Replay (imagesAt s) s events (captured s))
    (stack : (captured s).reg 2#5 = s.reg 2#5 - 544#64)
    (frame : ∀ p, ¬(savedArea s).Contains p → (captured s).mem.cells p = s.mem.cells p)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem)
    (grants : ImageGrants s s) (initial : EntryChildCode s) :
    CodeState s (captured s) := by
  have loadedOut := path.keeps_code loaded
  have grantsOut := image_grants_preserved s s (captured s) path grants
  let oldD := doubleAnchor s (prepared s)
  let newD := doubleAnchor s (captured s)
  let oldA := addAnchor s (prepared s)
  let newA := addAnchor s (captured s)
  have stackD : activeStack newD = activeStack oldD := by
    rw [double_anchor_stack, double_anchor_stack]
    unfold activeStack
    rw [stack, prepared_stack]
  have stackA : activeStack newA = activeStack oldA := by
    rw [add_anchor_stack, add_anchor_stack]
    unfold activeStack
    rw [stack, prepared_stack]
  have dLoaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) newD.mem := by
    rw [double_anchor_mem]; exact loadedOut
  have aLoaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) newA.mem := by
    rw [add_anchor_mem]; exact loadedOut
  have dGrants : ImageGrants s newD := by
    refine ⟨?_, grantsOut.even⟩
    intro r
    rw [double_anchor_mem]
    exact grantsOut.executable r
  have aGrants : ImageGrants s newA := by
    refine ⟨?_, grantsOut.even⟩
    intro r
    rw [add_anchor_mem]
    exact grantsOut.executable r
  have dp : Crypto.BlsG1Double.Standard.RISCV64.Placed newD newD :=
    double_placement s newD rfl dLoaded dGrants
  have ap : Crypto.BlsG1Add.Standard.RISCV64.Placed newA newA :=
    add_placement s newA rfl aLoaded aGrants
  have oldDMem : oldD.mem = s.mem := by rw [double_anchor_mem]; rfl
  have newDMem : newD.mem = (captured s).mem := double_anchor_mem s (captured s)
  have oldAMem : oldA.mem = s.mem := by rw [add_anchor_mem]; rfl
  have newAMem : newA.mem = (captured s).mem := add_anchor_mem s (captured s)
  have d := double_code_saved_generic s s (captured s) oldD newD path oldDMem newDMem
    stackD rfl frame initial.doubleSavedPool dp initial.double
  have a := add_code_saved_generic s s (captured s) oldA newA path oldAMem newAMem
    stackA rfl frame initial.addSavedPool initial.addSavedOne ap initial.add
  exact ⟨loadedOut, grantsOut, d, a⟩

#print axioms captured_code
end Crypto.BlsG1Mul.Standard.RISCV64
