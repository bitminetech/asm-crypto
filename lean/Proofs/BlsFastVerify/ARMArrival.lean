import Proofs.BlsFastVerify.ARMDispatch

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastVerify.ARM64.Stages

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

theorem entered_fixed (site : CallSite) (s : State) :
    (entered site s).readReg64 .x18 = s.readReg64 .x18 ∧
    (entered site s).vregs = s.vregs ∧ (entered site s).fpsr = s.fpsr ∧
    (entered site s).tpidrEl0 = s.tpidrEl0 := by
  cases site <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem invoke_paired {base : Address} (site : CallSite) {s t : State}
    (ps : s.pc = base + BitVec.ofNat 64 site.start) (pt : t.pc = base + BitVec.ofNat 64 site.start)
    (ls : s.status = .Running) (lt : t.status = .Running) (stack : s.sp = t.sp)
    (is : (imageAt base .wrapper).CodeLoaded s.mem)
    (it : (imageAt base .wrapper).CodeLoaded t.mem) :
    ∃ events, events.length ≤ 6 ∧ LinkedExecution (imageAt base) s events (entered site s) ∧
      LinkedExecution (imageAt base) t events (entered site t) := by
  have p := invoke_segment site ps is ls
  have q := invoke_segment site pt it lt
  rw [invoke_observations site base s ps,stack] at p
  rw [invoke_observations site base t pt] at q
  exact ⟨_,by rw [invoke_events_length]; cases site <;> decide,p,q⟩

theorem keeps_key (site : CallSite) (s : State) :
    (entered site s).readReg64 .x19 = s.readReg64 .x19 ∧
    (entered site s).readReg64 .x20 = s.readReg64 .x20 ∧
    (entered site s).readReg64 .x21 = s.readReg64 .x21 := by
  cases site <;> exact ⟨rfl,rfl,rfl⟩

#print axioms entered_fixed
#print axioms invoke_paired
#print axioms keeps_key

end Crypto.BlsFastVerify.ARM64.Stages
