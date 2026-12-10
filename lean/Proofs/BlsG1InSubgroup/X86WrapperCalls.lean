import Proofs.BlsG1InSubgroup.X86ScalarArguments

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.BlsG1InSubgroup.Image

set_option maxRecDepth 16000

def callOffset (adx : Bool) (site : Fin 12) : Nat :=
  (if adx then x86ADXCalls else x86Calls)[site.val]!

def targetDelta (adx : Bool) (site : Fin 12) : Int :=
  (callTargets (if adx then x86ADXMulPointDelta else x86MulPointDelta)
    (if adx then x86ADXMulFieldDelta else x86MulFieldDelta)
    (if adx then x86ADXAddFieldDelta else x86AddFieldDelta))[site.val]!

def callDisplacement (adx : Bool) (site : Fin 12) : Val :=
  BitVec.ofInt 64 (targetDelta adx site - Int.ofNat (callOffset adx site + 5))

def callInstruction (adx : Bool) (site : Fin 12) : Instr := ⟨.call (.rel (callDisplacement adx site)),5⟩

theorem calls_decoded (adx : Bool) :
    ∀ site : Fin 12, wrapperAt adx (callOffset adx site) = some (callInstruction adx site) := by
  cases adx <;> decide +kernel

theorem call_effect (adx : Bool) (site : Fin 12) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset adx site))
    (live : s.ms = none) (target : canonical (base + BitVec.ofInt 64 (targetDelta adx site)) = true) :
    step (callInstruction adx site) s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp-8#64),
      mem := s.mem.writeSize .q (s.regs.get .rsp-8#64) (s.rip+5#64),
      rip := base + BitVec.ofInt 64 (targetDelta adx site)} := by
  have exactAddress : s.rip + 5#64 + callDisplacement adx site =
      base + BitVec.ofInt 64 (targetDelta adx site) := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    have delta : ∀ a : Bool, ∀ i : Fin 12,
        BitVec.ofNat 64 (callOffset a i) + (5#64 + callDisplacement a i) =
          BitVec.ofInt 64 (targetDelta a i) := by decide +kernel
    rw [delta]
  unfold callInstruction
  rw [step_call_rel _ live (by rwa [exactAddress]),exactAddress]
  rfl

#print axioms calls_decoded
#print axioms call_effect

end Crypto.BlsG1InSubgroup.X86_64
