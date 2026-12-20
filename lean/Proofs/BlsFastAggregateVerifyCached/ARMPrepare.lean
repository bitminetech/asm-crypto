import Proofs.BlsFastAggregateVerifyCached.ARMInstall

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsAggregateKeys (install)
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64 (WordGrants)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def prepared (s : State) := initZ (runDecoded [firstKey] s)

theorem prepared_code (s : State) : runDecoded setup s = prepared s := by
  rw [setup,show firstKey :: initCode = [firstKey] ++ initCode by rfl,
    run_append,initCode,run_append,run_append]
  rfl

theorem prepare_effect (s : State) (base : BitVec 64) (pc : s.pc = base + 92#64)
    (g : InitSpace s.sp (base + 18736#64))
    (rx : WordGrants s.mem (base + 18736#64) s.sp 6)
    (ry : WordGrants s.mem (base + 18736#64) (s.sp+48#64) 6)
    (rz : ∀ i : Fin 6, s.mem.canWrite (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := prepared s
    t.mem = install s.mem s.sp (base + 18736#64) ∧
    t.sp = s.sp ∧ t.pc = base + 184#64 ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x1 + s.readReg64 .x9 ∧
    Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved
      (runDecoded [firstKey] s) t ∧ InitGrants (runDecoded [firstKey] s) := by
  obtain ⟨cursor,count,out,mem,sp,site,live⟩ := first_effect s
  have next : (runDecoded [firstKey] s).pc = base + 96#64 := by rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨grants,installed⟩ := initialize_effect _ base next (by rw [sp];exact g)
    (by rw [mem,sp];exact rx) (by rw [mem,sp];exact ry) (by rw [mem,sp];exact rz)
  obtain ⟨stack,status,final,frame⟩ := init_frame _ grants
  rw [mem,sp] at installed
  refine ⟨installed,stack.trans sp,?_,status.trans live,(frame.regs 20 (by decide)).trans cursor,frame,grants⟩
  rw [prepared,final,next,BitVec.add_assoc]
  rfl

#print axioms prepared_code
#print axioms prepare_effect

end Crypto.BlsFastAggregateVerifyCached.ARM64
