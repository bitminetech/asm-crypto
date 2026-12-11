import Proofs.BlsG1InSubgroup.X86Linked

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModAdd.X86_64 (DataGrants)

set_option maxRecDepth 16000

def fieldBase (base : Val) (site : Fin 10) : Val := if site = 9 then addBase base else mulBase base

def fieldEntry (adx : Bool) (site : Fin 10) (s : Cpu) : Cpu :=
  step (callInstruction adx (fieldCallSite site)) (execute (fieldSetup site) s)

theorem field_target (adx : Bool) (base : Val) (site : Fin 10) :
    base + BitVec.ofInt 64 (targetDelta adx (fieldCallSite site)) = fieldBase base site := by
  have deltas : ∀ profile : Bool, ∀ i : Fin 10,
      BitVec.ofInt 64 (targetDelta profile (fieldCallSite i)) =
        if i = 9 then BitVec.ofInt 64 Crypto.BlsG1InSubgroup.Image.x86AddFieldDelta
        else BitVec.ofInt 64 Crypto.BlsG1InSubgroup.Image.x86MulFieldDelta := by decide +kernel
  rw [deltas]
  by_cases add : site = 9 <;> simp [fieldBase, add, addBase, mulBase]

structure FieldEntry (adx : Bool) (site : Fin 10) (base : Val) (s t : Cpu) : Prop where
  left : t.regs.get .rdi = (fieldOperands site).1.value base s
  right : t.regs.get .rsi = (fieldOperands site).2.1.value base s
  result : t.regs.get .rdx = (fieldOperands site).2.2.value base s
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  pc : t.rip = fieldBase base site
  live : t.ms = none
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64)
    (base + BitVec.ofNat 64 (callOffset adx (fieldCallSite site)) + 5#64)
  link : t.mem.readSize .q (t.regs.get .rsp) =
    base + BitVec.ofNat 64 (callOffset adx (fieldCallSite site)) + 5#64

theorem field_entry (adx : Bool) (site : Fin 10) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (fieldSetupOffset site))
    (target : canonical (fieldBase base site) = true) : FieldEntry adx site base s (fieldEntry adx site s) := by
  obtain ⟨left, right, out, stack, callPC, active, memory⟩ := field_arguments adx site base s live pc
  unfold fieldEntry
  rw [call_effect adx (fieldCallSite site) base _ callPC active (by rwa [field_target])]
  exact ⟨by simpa only [Regs.get_set_ne _ .rsp .rdi _ (by decide)] using left,
    by simpa only [Regs.get_set_ne _ .rsp .rsi _ (by decide)] using right,
    by simpa only [Regs.get_set_ne _ .rsp .rdx _ (by decide)] using out,
    by simp only [Regs.get_set_same, stack], field_target adx base site,
    active, by rw [memory, stack, callPC],
    by simp only [Regs.get_set_same, readSize_writeSize_q, callPC]⟩

theorem field_setup_and_call (adx : Bool) (site : Fin 10) {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (fieldSetupOffset site)) (live : s.ms = none)
    (mapped : loaded (wrapperBytes adx) base s) (code : CodeAuthority (wrapperBytes adx) base a)
    (grants : DataGrants a (fieldSetup site) s)
    (stack : ∀ j < 8, let p := s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j
        canonical p = true ∧ a.writable p) :
    LinkedReplay (linkedFamily adx base) a s
      (Crypto.BlsG1Compress.X86_64.wrapperEvents (fieldSetup site) s ++
        [wrapperCallEvent adx (fieldCallSite site) (execute (fieldSetup site) s)])
      (fieldEntry adx site s) := by
  obtain ⟨_, _, _, setupStack, callPC, active, _⟩ := field_arguments adx site base s live pc
  obtain ⟨events, setup, _, observed⟩ := wrapper_replay (checked_field_arguments adx site)
    pc mapped code (wrapper_data_of_grants grants) active
  have call := wrapper_call_replay adx (fieldCallSite site) callPC active
    (setup.keeps_code code mapped) code (by simpa only [setupStack] using stack)
  rw [observed] at setup
  exact lift_wrapper (setup.append call)

#print axioms field_entry
#print axioms field_setup_and_call

end Crypto.BlsG1InSubgroup.X86_64
