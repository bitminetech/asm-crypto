import Proofs.BlsAggregate.ARMIteration
import Proofs.BlsAggregate.ARMCaptureTrace
import Proofs.BlsAggregate.ARMInitTrace
import Proofs.BlsAggregate.ARMExitPath
import Proofs.BlsG1Double.ARMResources

namespace Crypto.BlsAggregate.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded caller_region_write caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents writeWords_canRead)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsG1Double (pointRegion)
open EthLib.Cryptography.Bls (G1)

set_option maxRecDepth 19000
set_option maxHeartbeats 3800000

structure Resources (s : State) extends LoopResources s where
  live : s.status = .Running
  stackAligned : s.spAligned = true
  readStack : ∀ x, (layoutAt s).area.Contains x → s.mem.canRead x 1 = true
  writeStack : ∀ x, (layoutAt s).area.Contains x → s.mem.canWrite x 1 = true
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  inputRead : ∀ x, (header s).region.Contains x → s.mem.canRead x 1 = true
  outputWrite : ∀ x, (output s).Contains x → s.mem.canWrite x 1 = true
  poolRead : ∀ x, (oneLiteral s.pc).Contains x → s.mem.canRead x 1 = true
  one : literal s.mem (oneLiteral s.pc).base

variable {s t : State}

theorem Resources.capture (r : Resources s) :
    Captured s (afterCapture s) ∧
    LinkedExecution (imageAt s.pc) s (captureEvents s.pc s.sp (listBase s) (decide ((header s).count = 0)))
      (afterCapture s) := by
  have g := r.placed.good
  have aligned := r.stackAligned
  have fa := BlsG1Double.ARM64.aligned_sub s.sp 96#64 (beq_iff_eq.mp aligned) (by decide)
  have fit : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    change 3552 - 96 + 96 ≤ 3552;decide
  have w (i : Fin 12) :
      s.mem.canWrite (s.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have bound : 8 * i.val + 8 ≤ (layoutAt s).savedArea.bytes := by change _ ≤ 96;omega
    have ok := caller_region_write _ _ (g.extent _ _ fit)
      (fun x hit => r.writeStack x (g.inside _ _ fit x hit)) _ _ bound
    change s.mem.canWrite ((layoutAt s).savedArea.base + _) 8 = true at ok
    rw [g.saved_eq] at ok
    exact ok
  have read (off : Nat) (h : off+8 ≤ 24) :
      (frameMem s 96#64).canRead (listBase s + BitVec.ofNat 64 off) 8 = true := by
    have size : 24 ≤ (header s).region.bytes :=
      Nat.le_trans r.placed.input.afterHeader (Nat.le_trans (Nat.le_add_right _ _) r.placed.input.fits)
    have pre := caller_region_read _ _ r.placed.input.valid r.inputRead off 8 (h.trans size)
    unfold frameMem
    exact writeWords_canRead _ _ _ _ _ _ pre
  have a := capture_effect s (intact s r.placed) aligned fa w (read 8 (by decide)) (read 16 (by decide))
  have path := capture_path rfl r.code r.live a
  rw [capture_observations s (intact s r.placed) aligned fa w
    (read 8 (by decide)) (read 16 (by decide))] at path
  exact ⟨a,path⟩

#print axioms Resources.capture

end Crypto.BlsAggregate.ARM64
