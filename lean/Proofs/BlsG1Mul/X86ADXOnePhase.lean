import Proofs.BlsG1Mul.X86OneCopy
import Proofs.BlsG1Mul.X86ADXZeroPrep

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Mul.Standard.X86_64 (copyOne CopyFacts copy_one)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def oneLiteral (base : Val) := base + 63304#64
def oneSetup (second : Bool) : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := if second then 63023#64 else 63084#64},7⟩,
   ⟨.lea .q .rdx (fromReg .rsp (if second then 192#64 else 144#64)),8⟩]
def onePhase (second : Bool) : List Instr := oneSetup second ++ copyOne 6

theorem one_literal_is_child_pool (base : Val) :
    Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base) = (⟨oneLiteral base,48⟩ : Region) := by
  unfold Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion oneLiteral addBase Crypto.BlsG1MulProfileImage.x86ADXAddDelta
  apply congrArg (fun x : Val => (⟨x,48⟩ : Region))
  bv_omega

theorem one_images : span 56 14 = onePhase false ∧ span 70 14 = onePhase true ∧
    checkFragment 213 (onePhase false) = true ∧ checkFragment 274 (onePhase true) = true := by decide +kernel

theorem one_setup (base : Val) (s : Cpu) (second : Bool) (live : s.ms = none)
    (pc : s.rip = base + if second then 274#64 else 213#64) :
    let t := execute (oneSetup second) s
    t.regs.get .rcx = oneLiteral base ∧
    t.regs.get .rdx = s.regs.get .rsp + (if second then 192#64 else 144#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip+15#64 ∧ t.mem = s.mem ∧ t.ms = none := by
  cases second <;>
    simp (config := {decide := true}) [oneSetup,oneLiteral,execute,lea_reg,step,Op.lockIllegal,Operand.locked,
      Cpu.stopped,live,Cpu.setReg,Cpu.setRip,Ea.addr,Ea.offset,Value.writeView_q,Regs.get_set_ne,
      Regs.get_set_same,pc,BitVec.add_assoc,fromReg,Scale.toVal] <;> bv_omega

theorem one_materialized (base : Val) (s : Cpu) (second : Bool) (live : s.ms = none)
    (pc : s.rip = base + if second then 274#64 else 213#64)
    (poolValid : (⟨oneLiteral base,48⟩ : Region).Valid)
    (dstValid : (pointRegion (s.regs.get .rsp + (if second then 192#64 else 144#64))).Valid)
    (apart : (pointRegion (s.regs.get .rsp + (if second then 192#64 else 144#64))).Disjoint ⟨oneLiteral base,48⟩) :
    CopyFacts (execute (oneSetup second) s) (execute (onePhase second) s) 6 := by
  have setup := one_setup base s second live pc
  have pv : (⟨(execute (oneSetup second) s).regs.get .rcx,48⟩ : Region).Valid := by rw [setup.1]; exact poolValid
  have dv : (pointRegion ((execute (oneSetup second) s).regs.get .rdx)).Valid := by rw [setup.2.1]; exact dstValid
  have ap : (pointRegion ((execute (oneSetup second) s).regs.get .rdx)).Disjoint
      ⟨(execute (oneSetup second) s).regs.get .rcx,48⟩ := by rw [setup.1,setup.2.1]; exact apart
  have result := copy_one (execute (oneSetup second) s) setup.2.2.2.2.2 pv dv ap 6 (by decide)
  simpa [onePhase,Crypto.Poly1305.X86_64.execute_append] using result

#print axioms one_literal_is_child_pool
#print axioms one_images
#print axioms one_setup
#print axioms one_materialized
end Crypto.BlsG1Mul.Standard.X86_64.ADX
