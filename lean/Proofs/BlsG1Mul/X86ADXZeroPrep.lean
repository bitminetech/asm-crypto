import Proofs.BlsG1Mul.X86ADXChildHeld
import Proofs.BlsG1Add.X86StandardFillMemory

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax fillZ fill_z ZFacts)
open Crypto.BlsG1Add.Standard.X86_64 (clear_register)
open Crypto.BlsG1Add.Standard.X86_64 (WriteWord)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def zeroSetup : List Instr := [⟨.lea .q .rcx (fromReg .rsp 240#64),8⟩,clearEax]
def zeroPrep : List Instr := zeroSetup ++ fillZ 6

theorem zero_image : span 84 14 = zeroPrep ∧ checkFragment 335 zeroPrep = true := by decide +kernel

theorem zero_setup (s : Cpu) (live : s.ms = none) :
    let t := execute zeroSetup s
    t.regs.get .rcx = s.regs.get .rsp+240#64 ∧ t.regs.get .rax = 0#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip+10#64 ∧ t.mem = s.mem ∧ t.ms = none := by
  simp (config := {decide := true}) [zeroSetup,execute,lea_reg,clearEax,clear_register,
    Regs.get_set_ne,Regs.get_set_same,live,BitVec.add_assoc]

theorem zero_materialized (s : Cpu) (a : Authority) (live : s.ms = none)
    (write : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp+144#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    ZFacts (execute zeroSetup s) (execute zeroPrep s) (s.regs.get .rsp+144#64) 6 := by
  have setup := zero_setup s live
  have facts := fill_z (execute zeroSetup s) a (s.regs.get .rsp+144#64) setup.2.2.2.2.2 setup.2.1
    (by rw [setup.1]; bv_omega) write 6 (by decide)
  simpa [zeroPrep,Crypto.Poly1305.X86_64.execute_append] using facts.1

#print axioms zero_image
#print axioms zero_setup
#print axioms zero_materialized
end Crypto.BlsG1Mul.Standard.X86_64.ADX
