import Proofs.BlsSkToPk.RISCVPreparePath

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsSkToPk.Image (riscvInstructions)
open Crypto.X25519.Invert.RISCV64 (observations Op)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def mulEntry (s : CPU) := Child.multiply.entered (prepared (decided s))
def mulTrace (t : CPU) := prepareTrace t ++ Child.multiply.events (prepared t)

structure AtMul (s t : CPU) : Prop where
  pc : t.pc = mulBase s.pc
  link : t.reg 1#5 = s.pc+122#64
  stack : t.reg 2#5 = (layoutAt s).low
  output : t.reg 18#5 = s.reg 11#5
  point : t.reg 10#5 = (layoutAt s).low + 32#64
  scalar : t.reg 11#5 = (layoutAt s).low
  result : t.reg 12#5 = (layoutAt s).low + 176#64
  memory : Staged (layoutAt s) (key s) (launched s).mem t.mem

variable {s t : CPU}

theorem mul_step (h : Staging s t) (code : Loaded (imagesAt s) t.mem)
    (exec : CodeGrants riscvInstructions s.pc t) :
    Replay (imagesAt s) t (Child.multiply.events t) (Child.multiply.entered t) ∧
    AtMul s (Child.multiply.entered t) := by
  have pc : t.pc = s.pc + BitVec.ofNat 64 Child.multiply.site := h.pc
  obtain ⟨pos,link,sp,p,k,q,m,out⟩ := Child.multiply.effect s.pc t pc
  exact ⟨Child.multiply.replay pc code exec,pos,link,sp.trans h.stack,out.trans h.output,p.trans h.point,
    k.trans h.scalar,q.trans h.result,by rw [m];exact h.memory⟩

theorem call_public (c : Child) (pc : s.pc = t.pc) : c.events s = c.events t := by
  simp [Child.events,observations,Op.accesses,Crypto.BlsG1Mul.Standard.RISCV64.linkedCall,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,pc]

theorem mul_launch (h : Selected s t) (ok : accepted (key s) = true) (good : (layoutAt s).Good)
    (pools : Pools s) (code : Loaded (imagesAt s) t.mem) (exec : CodeGrants riscvInstructions s.pc t)
    (xy : WordGrants t (s.pc+25648#64) (t.reg 2#5+32#64) 12)
    (z : WordGrants t (s.pc+25216#64) (t.reg 2#5+128#64) 6) :
    Replay (imagesAt s) t (mulTrace t) (Child.multiply.entered (prepared t)) ∧
    AtMul s (Child.multiply.entered (prepared t)) := by
  have start : Starts s t := ⟨by rw [h.pc,destination,ok];rfl,by
    rw [h.stack];exact good.placement pools.xyValid pools.oneValid pools.gx pools.oz⟩
  have p := prepare_path start code exec xy z
  have args := staging (launch_effect s.pc s rfl) good pools h ok
  obtain ⟨q,a⟩ := mul_step args (p.keeps_code code) (rights_after p exec)
  exact ⟨p.append q,a⟩

end Crypto.BlsSkToPk.RISCV64
