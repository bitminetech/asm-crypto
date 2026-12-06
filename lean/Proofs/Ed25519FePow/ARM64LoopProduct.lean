import Proofs.Ed25519FePow.ARM64LoopProbe

namespace Crypto.Ed25519.FePow.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (nativeSaved)
open Crypto.Ed25519.PublicKey.ARM64
  (FieldAccess LinkedPath fieldProgram field_replays field_result linkedBranch linkedBranch_effect linkedBranch_replays)

structure ProductRun (base : Word) (s : Arm64.State) : Prop where
  placement : PowerProductPlacement base s
  pc : (multiplied s).pc = base + 120#64
  live : (multiplied s).status = .Running
  stack : (multiplied s).sp = (powerChosen (squared s)).sp
  keeps : ∀ i : Fin 3, let r := BitVec.ofNat 5 (19 + i.val)
    (multiplied s).readReg64 (.gpr r) = (powerChosen (squared s)).readReg64 (.gpr r)
  path : LinkedPath s (multiplied s)

private theorem product_site_control (s : Arm64.State) :
    (runDecoded powerProductArgs s).pc = s.pc + 12#64 ∧
      (runDecoded powerProductArgs s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
  simp only [BitVec.add_assoc]
  rfl

private theorem argument_register (s : Arm64.State) (disp : Word) (i : Fin 3) :
    let r := .gpr (BitVec.ofNat 5 (19 + i.val))
    (linkedBranch (runDecoded powerProductArgs s) disp).readReg64 r = s.readReg64 r := by
  have small : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases small i with rfl | rfl | rfl <;> rfl

theorem product_keeps (s : Arm64.State) (i : Fin 3) :
    let r := .gpr (BitVec.ofNat 5 (19 + i.val))
    (productEntry s).readReg64 r = (powerChosen (squared s)).readReg64 r :=
  argument_register (powerChosen (squared s)) (BitVec.ofNat 64 multiplierOffset - 116#64) i

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem run_product {base s i e} (start : LoopStart base s) (probe : ProbeRun base s i e)
    (taken : (powerChosen (squared s)).pc = base + 104#64) : ProductRun base s := by
  let before := powerChosen (squared s)
  let disp := BitVec.ofNat 64 multiplierOffset - 116#64
  have control := product_site_control before
  have site : (productSite s).pc = base + 116#64 := by
    rw [show (productSite s).pc = _ from control.1, taken, BitVec.add_assoc]
    rfl
  have live : (productSite s).status = .Running := control.2.trans probe.live
  obtain ⟨_, probeTrace⟩ := probe.path
  have text := probeTrace.keepsCode start.wrapper
  have prelude : PowerPath base before (productSite s) :=
    PowerPath.fragment power_decodes.2.2.2.2.2.1 taken text live
  have call := linkedBranch_replays instructions base (productSite s) 116 disp
    (by decide) power_decodes.2.2.2.2.2.2.1 site (prelude.keepCode text) live
  have entry := linkedBranch_effect (productSite s) disp
  have args : let t := productEntry s
      t.readReg64 .x0 = before.sp + 32#64 ∧ t.readReg64 .x1 = before.sp + 32#64 ∧
        t.readReg64 .x2 = before.sp ∧ t.sp = before.sp ∧ t.mem = before.mem := by
    unfold productEntry
    simpa using call_arguments before 0#12 disp
  have toward : LinkedPath s (productEntry s) :=
    probe.path.trans (prelude.linked.trans (LinkedPath.from call (by decide +kernel)))
  obtain ⟨events, towardTrace⟩ := toward
  have toward : LinkedPath s (productEntry s) := ⟨events, towardTrace⟩
  have stack := args.2.2.2.1
  have slots : FieldSlots (productEntry s) := start.slots.transport toward (stack.trans probe.stack)
  have access : FieldAccess .mul (productEntry s) := field_access slots false
    (args.1.trans (congrArg (· + 32#64) stack.symm))
    (args.2.1.trans (congrArg (· + 32#64) stack.symm)) (args.2.2.1.trans stack.symm)
  have calleeText := towardTrace.keepsCode start.multiplier
  have target : (productEntry s).pc = base + BitVec.ofNat 64 multiplierOffset := by
    rw [show (productEntry s).pc = _ from entry.target, site, BitVec.add_assoc]
    rfl
  have mulLive := entry.status.trans live
  obtain ⟨_, native⟩ := field_replays .mul _ (productEntry s) access target mulLive calleeText
  have result := field_result .mul (productEntry s) access
  have ret : (multiplied s).pc = base + 120#64 := by
    rw [show (multiplied s).pc = _ from result.returned.trans entry.link, site, BitVec.add_assoc]
    rfl
  have path : LinkedPath (productEntry s) (multiplied s) :=
    LinkedPath.from native (by decide +kernel)
  refine ⟨⟨text, site, live, access, calleeText⟩, ret, result.status.trans mulLive, result.stack.trans stack, ?_,
    toward.trans path⟩
  intro i
  have saved : ∀ i : Fin 3, nativeSaved (BitVec.ofNat 5 (19 + i.val)).toNat = true := by decide +kernel
  exact (result.keeps.regs _ (saved i)).trans (product_keeps s i)

end Crypto.Ed25519.FePow.ARM64
