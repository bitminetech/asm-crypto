import Proofs.BlsAggregateKeys.RISCVTransfer
import Proofs.BlsAggregateKeys.RISCVIterate

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)

private def copyImages : Crypto.RISCV64.Linked.Images Part where
  bytes := fun _ => Crypto.BlsAggregateKeys.Image.riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

theorem repeat_sites (entry : CPU) :
    Crypto.RISCV64.Linked.checkFragment (imagesAt entry) .main 154 copyStart = true ∧
    Crypto.RISCV64.Linked.checkFragment (imagesAt entry) .main 160 repeatWord = true := by
  have t : Crypto.RISCV64.Linked.checkFragment copyImages .main 154 copyStart = true ∧
      Crypto.RISCV64.Linked.checkFragment copyImages .main 160 repeatWord = true := by
    decide +kernel
  exact t

theorem repeat_effect (s : CPU) :
    let t := execute repeatWord s
    t.reg 12 = s.reg 12 + 8#64 ∧ t.reg 13 = s.reg 13 + 8#64 ∧ t.reg 14 = s.reg 14 ∧
    t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 ∧ t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧
    t.mem = s.mem.write64 (s.reg 13) (s.mem.read64 (s.reg 12)) ∧
    t.pc = (if s.reg 13 + 8#64 = s.reg 14 then s.pc + 12#64 else s.pc) := by
  let u := execute transfer s
  have eq : execute repeatWord s = execute testLimit u := by
    simp only [repeatWord,u,execute,List.foldl_append]
  obtain ⟨a,b,c,d,e,f,g,m,p⟩ := word_step s
  obtain ⟨regs,mem,pc⟩ := limit_effect u
  have r (i) : (execute testLimit u).reg i = u.reg i := by simp only [CPU.reg,regs]
  rw [eq]
  refine ⟨(r _).trans a,(r _).trans b,(r _).trans c,(r _).trans d,
    (r _).trans e,(r _).trans f,(r _).trans g,mem.trans m,?_⟩
  have dst : u.reg 13 = s.reg 13 + 8#64 := b
  have lim : u.reg 14 = s.reg 14 := c
  have pos : u.pc = s.pc + 8#64 := p
  rw [pc,pos,dst,lim]
  split <;> bv_omega

end Crypto.BlsAggregateKeys.RISCV64
