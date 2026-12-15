import Proofs.BlsKeyCacheFill.X86Head

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}

variable {base : Word}

def scan (s : Cpu) := probe (addressed s)

structure Scanned (base : Word) (r : Request) (i : Nat) (s t : Cpu) : Prop where
  slot : InSlot r i t
  pc : t.rip = base + if (r.entryAt (byteView s.mem) i).hit (r.keyAt (byteView s.mem) i) then 472#64 else 165#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = s.ms

theorem scan_effect (a : Registers r i s) (v : r.Valid) (hi : r.active i)
    (site : s.rip = base+47#64) (read : Request.read (byteView s.mem) r.args = r)
    (live : s.ms = none) (quit : canonical (base+480#64) = true)
    (reject : canonical (base+165#64) = true) (again : canonical (base+472#64) = true) :
    Scanned base r i s (scan s) := by
  obtain ⟨z,m,p,sp,run⟩ := addressed_effect a v (lt_trans hi.2 v.stop_small) hi.2 read
    live (by rw [site,BitVec.add_assoc];exact quit)
  obtain ⟨h,n,q⟩ := probe_effect z (run.trans live)
    (by rw [p,site,BitVec.add_assoc,BitVec.add_assoc];exact reject)
    (by rw [p,site,BitVec.add_assoc,BitVec.add_assoc];exact again)
  refine ⟨z.keep h,?_,h.stack.trans sp,n.trans m,h.live.trans run⟩
  rw [scan,q,p,site,m]
  split <;> simp [BitVec.add_assoc]

def prepare (s : Cpu) := execute validateArgs s
def launch (base : Word) (s : Cpu) := Child.validate.entered base (prepare s)

theorem prepare_effect (s : Cpu) (live : s.ms = none) :
    let t := prepare s
    Steady s t ∧ t.mem = s.mem ∧ t.rip = s.rip+7#64 ∧
      t.regs.get .rdi = s.regs.get .r14 ∧
      t.regs.get .rsi = s.regs.get .rsp := by
  obtain ⟨key,out,index,cache,bound,keys,input,entry,m,sp,p,run⟩ := validateArgs_effect s live
  exact ⟨⟨sp,keys,index,bound,cache,input,entry,run.trans live.symm⟩,m,p,key,out⟩

theorem launch_regs (a : InSlot r i s) (base : Word) : InSlot r i (Child.validate.entered base s) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [Child.entered,Crypto.BlsG1Mul.Standard.X86_64.called,
    Regs.get_set_same,Regs.get_set_ne,a.keys,a.index,a.cache,a.bound,a.key,a.entry]

end Crypto.BlsKeyCacheFill.X86_64
