import Proofs.BlsG1InSubgroup.RISCVWrapperData

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance pc_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded DataGrants)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

def inputMarker : List Op := [.setIfZero 19 5]
def productMarker : List Op := [.core (.sltu 20 0 5)]
def compareMarker : List Op := [.setIfZero 5 5,.core (scalar (.and 20 20 5) 4)]

theorem marker_bytes :
    checkFragment riscvInstructions 56 inputMarker = true ∧
    checkFragment riscvInstructions 116 productMarker = true ∧
    checkFragment riscvInstructions 218 compareMarker = true := by
  decide +kernel

theorem input_marker (s : CPU) :
    let t := runDecoded inputMarker s
    t.reg 19#5 = boolWord (s.reg 5#5 == 0) ∧ t.mem = s.mem ∧ t.pc = s.pc + 4#64 := by
  simp [inputMarker,runDecoded,Op.step,boolWord,reg_put,pc_advance,beq_iff_eq]

theorem product_marker (s : CPU) :
    let t := runDecoded productMarker s
    t.reg 20#5 = boolWord (s.reg 5#5 != 0) ∧ t.mem = s.mem ∧ t.pc = s.pc + 4#64 := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  have order : (0 < (s.reg 5#5).toNat) ↔ s.reg 5#5 ≠ 0#64 := by bv_omega
  simp [productMarker,runDecoded,Op.step,Crypto.Poly1305.RISCV64.Op.step,boolWord,
    reg_put,pc_advance,zero,order,bne_iff_ne]

theorem compare_marker (s : CPU) (finite : Bool)
    (flag : s.reg 20#5 = boolWord finite) :
    let t := runDecoded compareMarker s
    t.reg 20#5 = boolWord (finite && (s.reg 5#5 == 0)) ∧ t.mem = s.mem ∧ t.pc = s.pc + 8#64 := by
  by_cases eq : s.reg 5#5 = 0#64 <;> cases finite <;>
    simp [compareMarker,runDecoded,Op.step,scalar,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,boolWord,reg_put,reg_advance,pc_advance,flag,eq,
      BitVec.add_assoc]

theorem result_grants (s : CPU)
    (write : (Access.write (s.reg 18#5) .double).permitted s.mem = true) :
    DataGrants (wrapperSpan 107 5) s := by
  rw [result_code]
  simp [DataGrants,resultTail,Op.step,Op.accesses,scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    reg_put,reg_advance,write]

#print axioms marker_bytes
#print axioms input_marker
#print axioms product_marker
#print axioms compare_marker
#print axioms result_grants

end Crypto.BlsG1InSubgroup.RISCV64
