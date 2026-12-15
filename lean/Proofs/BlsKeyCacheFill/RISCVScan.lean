import Proofs.BlsKeyCacheFill.RISCVHead

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

variable {base : Word}

def scan (s : CPU) := probe (addressed s)

structure Scanned (base : Word) (r : Request) (i : Nat) (s t : CPU) : Prop where
  slot : InSlot r i t
  pc : t.pc = base + if (r.entryAt s.mem i).hit (r.keyAt s.mem i) then 214#64 else 134#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem

theorem scan_effect (a : Registers r i s) (v : r.Valid) (hi : r.active i)
    (site : s.pc = base+56#64) (read : Request.read s.mem r.args = r) :
    Scanned base r i s (scan s) := by
  obtain ⟨z,m,p,sp⟩ := addressed_effect a v (lt_trans hi.2 v.stop_small) hi.2 read
  obtain ⟨h,n,q⟩ := probe_effect z
  refine ⟨z.keep h,?_,h.stack.trans sp,n.trans m⟩
  rw [scan,q,p,site,m]
  split <;> simp [BitVec.add_assoc]

def prepare (s : CPU) := execute validateArgs s
def launch (base : Word) (s : CPU) := Child.validate.entered (prepare s)

theorem prepare_effect (s : CPU) :
    let t := prepare s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc+4#64 ∧
      t.reg 10#5 = s.reg 25#5 ∧
      t.reg 11#5 = s.reg 2#5 := by
  obtain ⟨key,out,index,cache,bound,keys,input,entry,m,sp,p⟩ := validateArgs_effect s
  exact ⟨⟨sp,keys,index,bound,cache,input,entry⟩,m,p,key,out⟩

theorem launch_regs (a : InSlot r i s) (base : Word) : InSlot r i (Child.validate.entered s) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [Child.entered,Crypto.BlsG1Mul.Standard.RISCV64.linkedCall,
    execute,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg]
  all_goals first | exact a.keys | exact a.index | exact a.bound | exact a.cache | exact a.key | exact a.entry

end Crypto.BlsKeyCacheFill.RISCV64
