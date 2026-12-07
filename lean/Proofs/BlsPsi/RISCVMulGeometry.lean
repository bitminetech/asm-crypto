import Proofs.BlsPsi.RISCVNegSail

set_option maxRecDepth 16000

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.HMACSHA256 (regionSlice)

namespace Mul
export Crypto.BlsFp2Mul.RISCV64 (Invocation left right destination stack constants parameters extent)
end Mul

def multiplierSlice (base : Addr) (y : Bool) : Region :=
  regionSlice (multipliersArea base) (if y then 96 else 0) 96

def workCoordinate (s : CPU) (y : Bool) : Region := regionSlice (frame s) (1648 + if y then 96 else 0) 96
def temporary (s : CPU) : Region := regionSlice (frame s) 1840 96
def multiplyStack (s : CPU) : Region := regionSlice (frame s) 1264 384

structure MulCoordinates {base : Addr} (c : Invocation base) (y : Bool) (t : CPU) : Prop where
  pc : t.pc = Child.mulX.base base
  left : Mul.left t = multiplierSlice base y
  right : Mul.right t = temporary c.cpu
  target : Mul.destination t = workCoordinate c.cpu y
  stack : Mul.stack t = multiplyStack c.cpu
  sp : t.reg 2 = c.cpu.reg 2-400#64
  link : t.reg 1 = base + BitVec.ofNat 64 ((mulSite y).site + 4)
  pool : Mul.constants t = mulPool base c.cpu
  code : ∀ i : Crypto.BlsFp2Mul.RISCV64.Image, Mul.extent t i = (Image.multiply i).extent c.cpu base

theorem mul_coordinates {base : Addr} {c : Invocation base} {s : CPU} (y : Bool)
    (pc : s.pc = base+BitVec.ofNat 64 (mulOffset y)) (sp : s.reg 2 = c.cpu.reg 2-400#64)
    (multipliers : s.reg 19 = (multipliersArea base).base) :
    MulCoordinates c y (runDecoded (mulPacket y) s) := by
  have a := multiply_arguments s y
  have call := multiply_at_child y pc
  have reached := call.pc.trans (show (mulSite y).base base = Child.mulX.base base by cases y <;> rfl)
  have stackReg := (call.reg 2 (by decide)).trans (a.2.2.2.2.2.trans sp)
  refine ⟨reached,?_,?_,?_,?_,stackReg,call.ret,?_,?_⟩
  · change (⟨(runDecoded (mulPacket y) s).reg 11,96⟩ : Region) = _
    rw [call.reg _ (by decide),a.2.1,multipliers,multiplierSlice]
    cases y <;> rfl
  · change (⟨(runDecoded (mulPacket y) s).reg 12,96⟩ : Region) = _
    rw [call.reg _ (by decide),a.2.2.1,sp]
    change (⟨c.cpu.reg 2-400#64+192#64,96⟩ : Region) = ⟨c.cpu.reg 2-2048#64+1840#64,96⟩
    apply congrArg (fun address => (⟨address,96⟩ : Region))
    bv_omega
  · change (⟨(runDecoded (mulPacket y) s).reg 10,96⟩ : Region) = _
    rw [call.reg _ (by decide),a.1,sp]
    cases y
    · change (⟨c.cpu.reg 2-400#64+0#64,96⟩ : Region) = ⟨c.cpu.reg 2-2048#64+1648#64,96⟩
      apply congrArg (fun address => (⟨address,96⟩ : Region))
      bv_omega
    · change (⟨c.cpu.reg 2-400#64+96#64,96⟩ : Region) = ⟨c.cpu.reg 2-2048#64+1744#64,96⟩
      apply congrArg (fun address => (⟨address,96⟩ : Region))
      bv_omega
  · change (⟨(runDecoded (mulPacket y) s).reg 2-384#64,384⟩ : Region) = _
    rw [stackReg]
    change (⟨c.cpu.reg 2-400#64-384#64,384⟩ : Region) = ⟨c.cpu.reg 2-2048#64+1264#64,384⟩
    apply congrArg (fun address => (⟨address,384⟩ : Region))
    bv_omega
  · unfold Crypto.BlsFp2Mul.RISCV64.constants mulPool withCode
    rw [reached]
    rfl

  · intro i
    cases i <;>
      simp only [Crypto.BlsFp2Mul.RISCV64.extent,Crypto.BlsFp2Mul.RISCV64.Image.addr,
        Image.extent,Image.address,Image.bytes,withCode,reached]

end Crypto.BlsPsi.RISCV64
