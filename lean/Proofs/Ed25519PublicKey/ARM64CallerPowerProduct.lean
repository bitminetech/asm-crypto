import Proofs.Ed25519PublicKey.ARM64CallerPowerSquare
import Proofs.Ed25519PublicKey.ARM64PowerPublicPointer

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)
open Crypto.X25519.Invert (exponent)

structure PowerCallerProbe (root base table : Word) (s : Arm64.State) (i : Fin 255) : Prop where
  square : PowerCallerSquare root base table s i
  access : PowerProbeInput (squared s) i
  branch : (powerChosen (squared s)).pc = base + (if exponent.testBit i.val then 104#64 else 120#64)
  live : (powerChosen (squared s)).status = .Running
  stack : (powerChosen (squared s)).sp = root - 640#64
  path : LinkedPath s (powerChosen (squared s))

private theorem runningAfter {s t events} (run : LinkedReplay s events t) : t.status = .Running := by
  induction run with
  | nil _ active => exact active
  | step _ _ _ _ _ ih => exact ih

theorem callerPower_probe {root base table s} {scope : BorrowScope} (call : PowerLoopCaller root base table s)
    (permissions : ScopedPermissions scope s.mem) (outside : ∀ j : Fin 32, ¬scope.exclusive (table + BitVec.ofNat 64 j.val))
    (i : Fin 255) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val) :
    PowerCallerProbe root base table s i := by
  have square := callerPower_squares call i index
  have access := callerPower_probeInput call square permissions outside
  have text := call.text.transport square.path
  have actual := powerProbe_replays base (squared s) i access square.squaredPC text.code square.squaredLive
  have path := square.path.trans actual.linked
  obtain ⟨events, run⟩ := path
  have branch : (powerChosen (squared s)).pc = base + (if exponent.testBit i.val then 104#64 else 120#64) := by
    rw [(powerChosen_effect _ i access).1, square.squaredPC, BitVec.add_assoc]
    split <;> rfl
  exact ⟨square, access, branch, runningAfter run, (chosen_stack _).trans square.squaredStack, ⟨events, run⟩⟩

private theorem productSetupControl (s : Arm64.State) :
    (runDecoded powerProductArgs s).pc = s.pc + 12#64 ∧ (runDecoded powerProductArgs s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
  rw [BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
  rfl

structure PowerCallerProduct (root base table : Word) (s : Arm64.State) (i : Fin 255) : Prop where
  place : PowerProductPlacement base s
  returned : (multiplied s).pc = base + 120#64
  live : (multiplied s).status = .Running
  path : LinkedPath s (multiplied s)

set_option maxRecDepth 8192 in
theorem callerPower_product {root base table s i} (call : PowerLoopCaller root base table s)
    (probe : PowerCallerProbe root base table s i) (taken : (powerChosen (squared s)).pc = base + 104#64) :
    PowerCallerProduct root base table s i := by
  let chosen := powerChosen (squared s)
  let site := productSite s
  have control := productSetupControl chosen
  have sitePC : site.pc = base + 116#64 := by
    rw [show site.pc = _ from control.1, taken, BitVec.add_assoc]
    rfl
  have alive := control.2.trans probe.live
  have text := (call.text.transport probe.path).code
  have prep := PowerPath.fragment power_decodes.2.2.2.2.2.1 taken text alive
  have branch := linkedBranch_replays Ed25519PublicKeyImage.ARM64.fe_pow base site 116 (320#64 - 116#64)
    (by decide) power_decodes.2.2.2.2.2.2.1 sitePC (prep.keepCode text) alive
  have forms : [Arm64.Instr.bl (320#64 - 116#64)].all linkedInstruction = true := by decide +kernel
  have toward : LinkedPath s (productEntry s) := probe.path.trans (prep.linked.trans (LinkedPath.from branch forms))
  have view := linkedBranch_effect site (320#64 - 116#64)
  have args := productArguments s
  have moved := args.2.2.2.1.symm
  have stack := args.2.2.2.1.trans probe.stack
  have access : FieldAccess .mul (productEntry s) :=
    powerFieldAccess stack 32 32 0 (by decide) (by decide) (by decide)
      (args.1.trans (congrArg (· + 32#64) moved)) (args.2.1.trans (congrArg (· + 32#64) moved))
      (args.2.2.1.trans (moved.trans (BitVec.add_zero _).symm)) call.stackFits call.stackAligned (call.rights.transport toward)
  have code := (call.text.transport toward).multiplication
  have destination : (productEntry s).pc = base + 320#64 := by
    rw [show (productEntry s).pc = _ from view.target, sitePC, BitVec.add_assoc]
    rfl
  have entering := view.status.trans alive
  have body := field_replays .mul (base + 320#64) (productEntry s) access destination entering code
  have result := field_result .mul (productEntry s) access
  have link := result.returned.trans view.link
  have back : (multiplied s).pc = base + 120#64 := by
    rw [show (multiplied s).pc = _ from link, sitePC, BitVec.add_assoc]
    rfl
  exact ⟨⟨text, sitePC, alive, access, code⟩, back, result.status.trans entering, toward.trans (PowerMulPath.linked body)⟩

end Crypto.Ed25519.PublicKey.ARM64
