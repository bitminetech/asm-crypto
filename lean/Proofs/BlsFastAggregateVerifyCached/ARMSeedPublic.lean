import Proofs.BlsFastAggregateVerifyCached.ARMInitPath

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

theorem setup_length (s : State) : (decodedEvents setup s).length = 23 := rfl

theorem first_registers (s : State) :
    RegisterFrame (fun i => nativeSaved i && decide (i ≠ 20)) s (runDecoded [firstKey] s) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro r h
  have ne : r ≠ 20#5 := by
    rintro rfl
    contradiction
  simp (config := {decide := true}) [firstKey,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubShift,Arm64.evalAddSub,
    Arm64.State.readReg64,Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,
    Arm64.RegFile.read,Arm64.RegFile.write,ne]

theorem prepared_registers (s : State) (g : InitGrants (runDecoded [firstKey] s)) :
    RegisterFrame (fun i => nativeSaved i && decide (i ≠ 20)) s (prepared s) := by
  have f := (init_frame _ g).2.2.2
  exact (first_registers s).trans
    ⟨fun r hr => f.regs r (Bool.and_eq_true_iff.mp hr).1,f.vectors,f.fpsr,f.threadPointer⟩

#print axioms setup_length
#print axioms first_registers
#print axioms prepared_registers

end Crypto.BlsFastAggregateVerifyCached.ARM64
