import Proofs.Secp256k1LiftX.RISCVCopyRun
import Proofs.Secp256k1LiftX.Parity

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64 (reg_zero reg_put)
open Crypto.Poly1305.RISCV64 (Op scalar)

def parityCode : List Op :=
  [scalar (.load .double 5 2 96) 2,scalar (.xor 5 5 19) 4,scalar (.andi 5 5 1) 4,
   scalar (.branch .eq 5 0 26) 4]

theorem parity_checked : checkedBlock 612 parityCode = true := by decide +kernel

def keep (s : CPU) := sameParity (s.mem.read64 (s.reg 2 + 96#64)) (s.reg 19)

structure ParityResult (s t : CPU) : Prop where
  memory : t.mem = s.mem
  pc : t.pc = s.pc + if keep s then 36#64 else 14#64
  stack : t.reg 2 = s.reg 2
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pool : t.reg 27 = s.reg 27
  tag : t.reg 19 = s.reg 19

private theorem low_mask (v : BitVec 64) : (v &&& 1#64) = 0#64 ↔ (!v.getLsbD 0) = true := by
  constructor
  · intro h
    have e := congrArg (fun w : BitVec 64 => w.getLsbD 0) h
    simpa using e
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i
    cases i <;> simp_all

theorem parity_result (s : CPU) : ParityResult s (execute parityCode s) := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  by_cases b : (s.mem.read64 (s.reg 2#5 + 96#64))[0] = (s.reg 19#5)[0] <;>
    constructor <;> simp (config := {decide := true}) [parityCode,execute,scalar,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load,reg_put,zero,Crypto.RISCV64.Branch.taken,Crypto.RISCV64.reg_advance,b,
    BitVec.add_assoc,keep,sameParity,low_mask, -BitVec.toNat_xor,-BitVec.toNat_and] <;> try rfl

  all_goals simp (config := {decide := true}) [CPU.reg,CPU.put,CPU.advance,Vector.getElem_set]

end Crypto.Secp256k1.LiftX.RISCV64
