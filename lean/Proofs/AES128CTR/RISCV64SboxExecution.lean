import Proofs.AES128CTR.RISCV64SboxCore

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

def sourcePlanes (s : CPU) : Planes 64 := fun i => s.mem.read64 (laneAddress s i)

def executeSboxBody (s : CPU) : CPU := (List.finRange 8).foldl runAffineLane (executeSboxCore s)

attribute [local irreducible] executeSboxCore runAffineLane

theorem sbox_body_effect (s : CPU) :
    let out := executeSboxBody s
    sourcePlanes out = substitute (squareInputs s) ∧ out.reg 10#5 = s.reg 10#5 := by
  let core := executeSboxCore s
  obtain ⟨value, frame, _⟩ := sbox_core_effect s
  obtain ⟨written, pointer, _⟩ := affine_fold_effect core (List.finRange 8)
  have same := pointer.trans frame.output
  refine ⟨?_, same⟩
  funext i
  change (executeSboxBody s).mem.read64 (laneAddress (executeSboxBody s) i) = _
  unfold laneAddress executeSboxBody
  rw [pointer, written]
  change (writeLanes core.mem (core.reg 10#5) (affine (squareOutputs core)) (List.finRange 8)).read64
    (core.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) = _
  rw [write_lanes_agree, writeWords_word _ _ _ _ _ i.isLt (by decide), value]
  have index : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [index]
  rfl

end Crypto.AES128CTR.RISCV64
