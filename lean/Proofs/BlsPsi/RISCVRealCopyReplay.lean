import Proofs.BlsPsi.RISCVRealCopy
import Proofs.BlsPsi.RISCVContext
import Proofs.BlsFp2Mul.RISCVCopyPath

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded run_append observations observations_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copyLoop runCopy)
open Crypto.BlsFp2Mul.RISCV64 (copyData copyControl loopTrace copy_six)

private theorem splice {base : Addr} {s t u : CPU} {front tail}
    (a : Replay riscvInstructions base s front t) (b : Replay riscvInstructions base t tail u) :
    Replay riscvInstructions base s (front ++ tail) u := by
  induction a with
  | nil => exact b
  | step fetched granted _ ih => exact .step fetched granted (ih b)

structure CopyLoopRights {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  sourceValid : (copiedRegion (source s) 6).Valid
  targetValid : (copiedRegion (target s) 6).Valid
  disjoint : (copiedRegion (target s) 6).Disjoint (copiedRegion (source s) 6)
  readable : ∀ i : Nat, i < 6 → (Access.read (source s + BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true
  writable : ∀ i : Nat, i < 6 → (Access.write (target s + BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true

inductive CopySite where
  | real (y : Bool)
  | one

def CopySite.offset : CopySite → Nat
  | .real y => copyLoopOffset y
  | .one => 190

theorem copy_fragment (site : CopySite) :
    checkFragment riscvInstructions site.offset copyData = true ∧
    checkFragment riscvInstructions (site.offset+8) copyControl = true := by
  cases site with
  | real y => cases y <;> decide +kernel
  | one => decide +kernel

set_option maxRecDepth 18000 in
theorem copy_replay {base : Addr} {c : Invocation base} {s : CPU} (site : CopySite)
    (ctx : Context c s) (pc : s.pc = base+BitVec.ofNat 64 site.offset)
    (count : s.reg 7 = 6#64) (rights : CopyLoopRights c s) (n : Nat) (fits : n ≤ 6) :
    Replay riscvInstructions base s (loopTrace s n) (runCopy s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let t := runCopy s n
    have before := ih (by omega)
    have mapped := ctx.advance before
    have shape := copy_six s count rights.targetValid rights.sourceValid (.inr rights.disjoint) n (by omega)
    have pos : t.pc = base+BitVec.ofNat 64 site.offset :=
      shape.pc.trans ((if_neg (by omega : n ≠ 6)).trans pc)
    have grants : SizedWindows 8 [29] [30] t := by
      constructor
      · intro r reg off _ limit
        have r29 : r = 29 := List.mem_singleton.mp reg
        have zero : off = 0 := by omega
        subst r; subst off
        rw [show t.reg 29 = source t by rfl,shape.src,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
        exact mapped.permission _ (rights.readable n (by omega))
      · intro r reg off _ limit
        have r30 : r = 30 := List.mem_singleton.mp reg
        have zero : off = 0 := by omega
        subst r; subst off
        rw [show t.reg 30 = target t by rfl,shape.dst,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
        exact mapped.permission _ (rights.writable n (by omega))
    have body := fragment_replay (copy_fragment site).1 pos (mapped.mapped.loaded .wrapper)
      (mapped.mapped.grants .wrapper) (sized_phase_grants grants (by decide +kernel))
    have mid := mapped.advance body
    have nextPC : (runDecoded copyData t).pc = base+BitVec.ofNat 64 (site.offset+8) := by
      rw [linear_run_pc copyData _ (by decide +kernel),pos,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    have ctl : SizedWindows 8 [] [] (runDecoded copyData t) := ⟨by simp,by simp⟩
    have tail := fragment_replay (copy_fragment site).2 nextPC (mid.mapped.loaded .wrapper)
      (mid.mapped.grants .wrapper) (sized_phase_grants ctl (by decide +kernel))
    change Replay riscvInstructions base s (loopTrace s n ++ observations copyLoop t) (runDecoded copyLoop t)
    rw [show copyLoop = copyData ++ copyControl by decide +kernel,observations_append,run_append]
    exact splice before (splice body tail)

def realCopyTrace (y : Bool) (s : CPU) : List (List Access) :=
  observations (copyArgs y) s ++ loopTrace (realReady y s) 6

theorem real_copy_replay {base : Addr} {c : Invocation base} {s : CPU} (y : Bool)
    (ctx : Context c s) (pc : s.pc = base + BitVec.ofNat 64 (copySetupOffset y))
    (rights : CopyLoopRights c (realReady y s)) :
    Replay riscvInstructions base s (realCopyTrace y s) (realCopied y s) := by
  have inferred : sizedPhaseChecked 8 [] [] (copyArgs y) = true := by cases y <;> decide +kernel
  have rightsSetup : SizedWindows 8 [] [] s := ⟨by simp, by simp⟩
  have setupPath := fragment_replay (copy_checked y).1 pc (ctx.mapped.loaded .wrapper)
    (ctx.mapped.grants .wrapper) (sized_phase_grants rightsSetup inferred)
  have args := copy_arguments y s
  have atLoop : (realReady y s).pc = base + BitVec.ofNat 64 (copyLoopOffset y) := by
    change (runDecoded (copyArgs y) s).pc = _
    rw [args.pc,pc,BitVec.add_assoc]
    cases y <;> rfl
  exact splice setupPath (copy_replay (.real y) (ctx.advance setupPath) atLoop args.count rights 6 (by decide))

end Crypto.BlsPsi.RISCV64
