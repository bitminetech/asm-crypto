import Proofs.BlsKeyCacheFill.ARMHead

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}

variable {base : Word}

def scan (s : State) := probe (addressed s)

structure Scanned (base : Word) (r : Request) (i : Nat) (s t : State) : Prop where
  slot : InSlot r i t
  pc : t.pc = base + if (r.entryAt s.mem i).hit (r.keyAt s.mem i) then 320#64 else 204#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

theorem scan_effect (a : Registers r i s) (v : r.Valid) (hi : r.active i)
    (site : s.pc = base+72#64) (read : Request.read s.mem r.args = r)
    (stride : s.mem.canRead (r.args.cache+8#64) 8 = true)
    (offset : s.mem.canRead (r.args.cache+16#64) 8 = true)
    (status : s.mem.canRead (r.slot i).base 8 = true)
    (stored : HasKey s.mem ((r.slot i).base+8#64))
    (input : HasKey s.mem (r.input i).base) :
    Scanned base r i s (scan s) := by
  obtain ⟨z,m,p,sp,run⟩ := addressed_effect a v (lt_trans hi.2 v.stop_small) hi.2 read stride offset
  obtain ⟨h,n,q⟩ := probe_effect z (by rw [z.entry,m];exact status)
    (by rw [z.entry,m];exact stored) (by rw [z.key,m];exact input)
  refine ⟨z.keep h,?_,h.stack.trans sp,n.trans m,h.live.trans run⟩
  rw [scan,q,p,site,m]
  split <;> simp [BitVec.add_assoc]

def prepare (s : State) := runDecoded validateArgs s
def launch (base : Word) (s : State) := Child.validate.entered (prepare s)

theorem prepare_effect (s : State) :
    let t := prepare s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc+8#64 ∧
      t.readReg64 .x0 = s.readReg64 .x23 ∧
      t.readReg64 .x1 = s.sp := by
  obtain ⟨key,out,index,bound,cache,keys,input,entry,m,sp,p,run⟩ := validateArgs_effect s
  exact ⟨⟨sp,keys,index,bound,cache,input,entry,run⟩,m,p,key,out⟩

theorem launch_regs (a : InSlot r i s) (base : Word) : InSlot r i (Child.validate.entered s) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [Child.entered,callAt,Crypto.ChaCha20.ARM64.execute,
    Arm64.execInstWithSvc,State.writeReg64,State.setPC,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write]
  all_goals first | exact a.keys | exact a.index | exact a.bound | exact a.cache | exact a.key | exact a.entry

end Crypto.BlsKeyCacheFill.ARM64
