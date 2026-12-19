import Proofs.P256PointLoad.X86FieldGrants

namespace Crypto.P256.PointLoad.X86_64

open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open X86
open Crypto.Baseline (Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.PointLoad.ARM64 (FieldOp plan)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

theorem operation_plan (i : Fin 9) : operationAt i = (plan i).operation := by
  have matching : ∀ j : Fin 9, operationAt j = (plan j).operation := by decide +kernel
  exact matching i

theorem child_canonical {base : Val} (c : Invocation base) (i : Fin 9) :
    canonical (base + BitVec.ofNat 64 (targetOffset i)) = true := by
  rw [target_operation]
  simpa only [Image.address, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    ((c.executable (.field (operationAt i))).code 0 (by cases operationAt i <;> decide +kernel)).1

theorem link_canonical {base : Val} (c : Invocation base) (i : Fin 9) :
    canonical (base + BitVec.ofNat 64 (linkOffset i)) = true := by
  have fits : ∀ j : Fin 9, linkOffset j < byteLength frameImage := by decide +kernel
  exact ((c.executable .parent).code (linkOffset i) (fits i)).1

def callTrace (i : Fin 9) (s : Cpu) : List Crypto.X86_64.Event :=
  parentTrace (callArguments i) s ++ [callEvent i (execute (callArguments i) s)]

def fieldTrace (i : Fin 9) (s : Cpu) : List Crypto.X86_64.Event :=
  callTrace i s ++ leafTrace (operationAt i) (entered i s)

theorem enter_observed {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s)
    (i : Fin 9) (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) :
    LinkedReplay (family base) c.authority s (callTrace i s) (entered i s) := by
  let ready := execute (callArguments i) s
  have prep := prepare_arguments i s engine.running
  have beforeCall : ready.rip = base + BitVec.ofNat 64 (branchOffset i) := by
    rw [show ready.rip = _ from prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have executable : CodeAuthority frameImage base c.authority :=
    ⟨(c.executable .parent).code, (c.executable .parent).separate⟩
  obtain ⟨head, replay⟩ := arguments_path i site engine.running (engine.images .parent) executable
  have front := parent_linked replay
  have code := front.keeps_code (c.executable .parent) (engine.images .parent)
  have link : ready.regs.get .rsp - 8#64 = (stackAt c.cpu).base + 48#64 := by
    rw [show ready.regs.get .rsp = _ from prep.stack, engine.stack]
    change c.cpu.regs.get .rsp - 184#64 - 8#64 = c.cpu.regs.get .rsp - 240#64 + 48#64
    bv_omega
  have write : DataPermitted c.authority ⟨true, ready.regs.get .rsp - 8#64, 8⟩ := by
    rw [link]
    exact permits_write c.writeStack 48 8 (by change 56 ≤ 240; decide)
  obtain ⟨found, allowed⟩ := call_fetch i beforeCall code executable write
  unfold callTrace
  rw [← parent_trace replay]
  exact front.append (call_linked i prep.live found allowed)

theorem enter_linked {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s)
    (i : Fin 9) (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) :
    ∃ events, LinkedReplay (family base) c.authority s events (entered i s) :=
  ⟨_, enter_observed engine i site⟩

theorem entered_preserves (i : Fin 9) (s : Cpu) (live : s.ms = none)
    (valid : canonical ((execute (callArguments i) s).rip + 5#64 + displacement i) = true) :
    (entered i s).regs.get .rbp = s.regs.get .rbp ∧
    (entered i s).regs.get .rbx = s.regs.get .rbx ∧ (entered i s).regs.get .r15 = s.regs.get .r15 := by
  let ready := execute (callArguments i) s
  let dst := step ⟨.call (.rel (displacement i)), 5⟩ ready
  have prep := prepare_arguments i s live
  have regs : dst.regs = ready.regs.set .rsp (ready.regs.get .rsp - 8#64) := by
    change (step ⟨.call (.rel (displacement i)), 5⟩ ready).regs = _
    rw [step_call_rel _ prep.live valid]
    rfl
  change dst.regs.get .rbp = _ ∧ dst.regs.get .rbx = _ ∧ dst.regs.get .r15 = _
  rw [regs]
  exact ⟨(Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbp)).trans prep.input,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)).trans prep.output,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r15)).trans prep.pool⟩

structure ChildReady {base : Val} (c : Invocation base) (op : FieldOp) (s : Cpu) : Prop where
  entry : s.rip = (Image.field op).address base
  loaded : Crypto.X86_64.LocalReplay.loaded (Image.field op).bytes ((Image.field op).address base) s
  data : Crypto.X86_64.LocalReplay.DataGrants c.authority (fieldCode op) s
  live : (fieldRun op s).ms = none
  running : s.ms = none
  mul : op = .mul → Crypto.P256.ModMul.X86_64.InputValues (reordered s)

theorem run_child_observed {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s)
    (i : Fin 9) (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (values : ∃ words, FieldEffect (operationAt i) (entered i s) (fieldRun (operationAt i) (entered i s)) words)
    (multiply : operationAt i = .mul → Crypto.P256.ModMul.X86_64.InputValues (reordered (entered i s))) :
    ∃ words, LinkedReplay (family base) c.authority s (fieldTrace i s) (fieldRun (operationAt i) (entered i s)) ∧
      FieldEffect (operationAt i) (entered i s) (fieldRun (operationAt i) (entered i s)) words ∧
      ChildReady c (operationAt i) (entered i s) := by
  let callee := entered i s
  let op := operationAt i
  have canonicalTarget := child_canonical c i
  have call := enter_call_effect i base s engine.running site canonicalTarget
  have entry : callee.rip = (Image.field op).address base := by
    rw [show callee.rip = _ from call.pc, target_operation]
    rfl
  have first := enter_observed engine i site
  have present := first.keeps_code (c.executable (.field op)) (engine.images (.field op))
  obtain ⟨words, effect⟩ := values
  have executable : CodeAuthority (Image.field op).bytes ((Image.field op).address base) c.authority :=
    ⟨(c.executable (.field op)).code, (c.executable (.field op)).separate⟩
  have allowed := (child_layout engine i site canonicalTarget).data op call.live multiply effect.live
  have body := field_observed op entry present executable allowed effect.live
  exact ⟨words, first.append body, effect, ⟨entry, present, allowed, effect.live, call.live, multiply⟩⟩

theorem run_child {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s)
    (i : Fin 9) (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (values : ∃ words, FieldEffect (operationAt i) (entered i s) (fieldRun (operationAt i) (entered i s)) words)
    (multiply : operationAt i = .mul → Crypto.P256.ModMul.X86_64.InputValues (reordered (entered i s))) :
    ∃ words events, LinkedReplay (family base) c.authority s events (fieldRun (operationAt i) (entered i s)) ∧
      FieldEffect (operationAt i) (entered i s) (fieldRun (operationAt i) (entered i s)) words := by
  obtain ⟨words, observed, effect, _⟩ := run_child_observed engine i site values multiply
  exact ⟨words, _, observed, effect⟩

end Crypto.P256.PointLoad.X86_64
