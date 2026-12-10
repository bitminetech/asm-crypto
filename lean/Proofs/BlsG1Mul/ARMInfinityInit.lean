import Proofs.BlsG1Mul.ARMOneReplay
import Proofs.BlsG1Mul.ARMOneNativeSaved
import Proofs.BlsG1Mul.ARMZeroSaved

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64 (WordGrants)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

def initX (s : State) := runDecoded (oneCode 0xc954#64 144) s
def initY (s : State) := runDecoded (oneCode 0xc930#64 192) (initX s)
def initZ (s : State) := runDecoded (zeroCode 240) (initY s)
def initCode : List Instr := oneCode 0xc954#64 144 ++ oneCode 0xc930#64 192 ++ zeroCode 240

structure InitGrants (s : State) : Prop where
  first : WordGrants s.mem (pool s 0xc954#64) (destination s 144) 6
  second : WordGrants (initX s).mem (pool (initX s) 0xc930#64) (destination (initX s) 192) 6
  zeros : ∀ i : Fin 6, (initY s).mem.canWrite ((initY s).sp + (240#12).zeroExtend 64 +
    BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true

theorem init_code : checkStraightLine program 148 initCode = true := by decide +kernel

theorem init_frame (s : State) (grants : InitGrants s) :
    (initZ s).sp = s.sp ∧ (initZ s).status = s.status ∧ (initZ s).pc = s.pc+88#64 ∧
    RegisterFrame nativeSaved s (initZ s) := by
  have x := one_frame s 0xc954#64 144 grants.first
  have y := one_frame (initX s) 0xc930#64 192 grants.second
  have z := zero_output (initY s) 240 grants.zeros
  have regX := one_native_saved s 0xc954#64 144
  have regY := one_native_saved (initX s) 0xc930#64 192
  have regZ := zero_saved (initY s) 240
  refine ⟨z.stack.trans (y.1.trans x.1), z.live.trans (y.2.1.trans x.2.1), ?_, (regX.trans regY).trans regZ⟩
  change (runDecoded (zeroCode 240) (initY s)).pc = _
  rw [z.pc]
  change (runDecoded (oneCode 0xc930#64 192) (initX s)).pc + 16#64 = _
  rw [y.2.2]
  change (runDecoded (oneCode 0xc954#64 144) s).pc + 36#64 + 16#64 = _
  rw [x.2.2, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem init_replay {base : BitVec 64} {s : State} (pc : s.pc = base+148#64)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) (grants : InitGrants s) :
    LinkedExecution base s (decodedEvents initCode s) (initZ s) := by
  have same : runDecoded initCode s = initZ s := by simp [initCode, initX, initY, initZ, run_append]
  rw [← same]
  exact fragment init_code pc loaded (same ▸ (init_frame s grants).2.1.trans live)

#print axioms init_frame
#print axioms init_replay
end Crypto.BlsG1Mul.ARM64
