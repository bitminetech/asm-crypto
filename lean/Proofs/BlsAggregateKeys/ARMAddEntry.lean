import Proofs.BlsAggregateKeys.ARMValidate
import Proofs.BlsAggregateKeys.ARMLaunchTrace
import Proofs.BlsAggregateKeys.ARMAddSpace
import Proofs.BlsG1AddAffine.ARMAmbient

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Double (pointValue coordinates readPoint onCurve)
open Crypto.BlsG1AddAffine.ARM64 (layout)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey BlsError)

set_option maxRecDepth 20000
set_option maxHeartbeats 5200000

structure Accepted (s : State) (i : Nat) (p q : G1 Fp) (t : State) : Prop where
  active : Active s t
  pc : t.pc = s.pc + 156#64
  regs : Registers s i t
  point : readPoint t.mem ((layoutAt s).low + 144#64) = BlsG1Uncompress.encodePoint q
  value : pointValue t.mem (layoutAt s).low = coordinates p

structure Adding (s : State) (i : Nat) (k : BLSPubkey) (p q : G1 Fp) (t : State) : Prop where
  active : Active s t
  pc : t.pc = addBase s.pc
  link : t.readReg64 .lr = s.pc + 172#64
  regs : Registers s i t
  areas : AddRegions (layoutAt s) 288 (addStack s) (BlsG1AddAffine.ARM64.layout t)
  operands : Operands (BlsG1AddAffine.ARM64.layout t) t.mem p k q

structure Added (s : State) (i : Nat) (p : G1 Fp) (t : State) : Prop where
  active : Active s t
  pc : t.pc = s.pc + 172#64
  regs : Registers s i t
  value : pointValue t.mem ((layoutAt s).low + 288#64) = coordinates p

structure Returning (s : State) (status : Address) (t : State) : Prop where
  active : Active s t
  pc : t.pc = s.pc + 296#64
  statusEq : t.readReg64 .x0 = status

variable {s t : State} {i : Nat} {k : BLSPubkey} {p q : G1 Fp}

theorem Validated.gate_path (r : Validated s i k p t) (code : (wrapper s.pc).CodeLoaded s.mem) :
    LinkedExecution (imageAt s.pc) t (decodedEvents gate t) (runDecoded gate t) ∧
    Active s (runDecoded gate t) := by
  obtain ⟨_,before⟩ := r.active.path
  have live : (runDecoded gate t).status = .Running := by rw [branch];exact r.active.live
  have run := segment fragments.2.2.2.2.1 r.pc (before.keeps_code code) live
  exact ⟨run,r.active.next run (by rw [branch];rfl) live (by rw [branch];rfl)⟩

theorem Validated.invalid (r : Validated s i k p t) {e : BlsError}
    (bad : G1.keyValidatePoint k = .error e) (code : (wrapper s.pc).CodeLoaded s.mem) :
    Returning s 5#64 (runDecoded gate t) := by
  have value := r.status.trans (rejected bad).2
  refine ⟨(r.gate_path code).2,?_,?_⟩
  · rw [branch,value,if_neg (by decide : (5#64) ≠ 0#64)]
    change t.pc + 144#64 = _
    rw [r.pc,BitVec.add_assoc];rfl
  · rw [branch];exact value

theorem Validated.valid (r : Validated s i k p t) (good : G1.keyValidatePoint k = .ok q)
    (code : (wrapper s.pc).CodeLoaded s.mem) : Accepted s i p q (runDecoded gate t) := by
  have value := r.status.trans (checked good).2
  refine ⟨(r.gate_path code).2,?_,?_,?_,?_⟩
  · rw [branch,value,if_pos rfl]
    change t.pc + 4#64 = _
    rw [r.pc,BitVec.add_assoc];rfl
  · rw [branch];exact ⟨r.regs.output,r.regs.key,r.regs.count⟩
  · rw [branch];exact r.point _ (checked good).1
  · rw [branch];exact r.value

theorem Accepted.add (r : Accepted s i p q t) (v : Placed s) (curve : onCurve p)
    (good : G1.keyValidatePoint k = .ok q) (code : (wrapper s.pc).CodeLoaded s.mem) :
    LinkedExecution (imageAt s.pc) t (addTrace t) (addEntry t) ∧
      Adding s i k p q (addEntry t) := by
  obtain ⟨_,before⟩ := r.active.path
  have run := add_path s.pc t r.pc (before.keeps_code code) r.active.live
  obtain ⟨pc,lr,sp,src,dst,res,out,key,num,mem,live⟩ := add_entry s.pc t r.pc
  have lo : t.sp = (layoutAt s).low := r.active.stack
  have areas := add_regions s v.good (BlsG1AddAffine.ARM64.layout (addEntry t)) (src.trans lo)
    (dst.trans (congrArg (· + 144#64) lo)) (res.trans (congrArg (· + 288#64) lo))
  refine ⟨run,r.active.next run sp (live.trans r.active.live) mem,pc,lr,
    ⟨out.trans r.regs.output,key.trans r.regs.key,num.trans r.regs.count⟩,areas,
    ⟨curve,good,?_,?_⟩⟩
  · rw [areas.first,mem];exact r.value
  · rw [areas.second,mem];exact affine_of_point r.point

end Crypto.BlsAggregateKeys.ARM64
