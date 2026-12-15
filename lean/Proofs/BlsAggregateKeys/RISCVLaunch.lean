import Proofs.BlsAggregateKeys.RISCVArgs
import Proofs.BlsAggregateKeys.RISCVPreparePath

namespace Crypto.BlsAggregateKeys.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.RISCV64.Linked (Replay Loaded fragment_replay)

def validateEntry (s : CPU) := Child.validate.entered (execute validateArgs s)
def validateTrace (s : CPU) := observations validateArgs s ++ Child.validate.events (execute validateArgs s)

theorem validate_entry (base : Addr) (s : CPU)
    (pc : s.pc = base + 134#64) :
    let t := validateEntry s
    t.pc = Child.validate.receiver base ∧ t.reg 1#5 = Child.validate.link base ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 10#5 = s.reg 19#5 ∧
    t.reg 11#5 = s.reg 2#5 + 144#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.mem = s.mem := by
  obtain ⟨src,dst,out,key,num,mem,sp,site⟩ := validateArgs_effect s
  have atCall : (execute validateArgs s).pc = base + BitVec.ofNat 64 Child.validate.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,link,st,a,b,c,m,d,f,g⟩ := Child.validate.effect base (execute validateArgs s) atCall
  refine ⟨dest,link,st.trans sp,a.trans src,b.trans dst,d.trans out,f.trans key,g.trans num,m.trans mem⟩

theorem validate_path (entry s : CPU) (pc : s.pc = entry.pc + 134#64)
    (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s) :
    Replay (imagesAt entry) s (validateTrace s) (validateEntry s) := by
  obtain ⟨src,dst,out,key,num,mem,sp,site⟩ := validateArgs_effect s
  have atCall : (execute validateArgs s).pc = entry.pc + BitVec.ofNat 64 Child.validate.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := fragment_replay (fragments entry).2.2.2.2.2.2.2.1 pc code exec
    (by rw [validateArgs_bytes];exact ⟨rfl,rfl,trivial⟩)
  exact run.append (Child.validate.replay atCall (run.keeps_code code) (run.keeps_exec exec))

def addEntry (s : CPU) := Child.add.entered (execute addArgs s)
def addTrace (s : CPU) := observations addArgs s ++ Child.add.events (execute addArgs s)

theorem add_entry (base : Addr) (s : CPU)
    (pc : s.pc = base + 144#64) :
    let t := addEntry s
    t.pc = Child.add.receiver base ∧ t.reg 1#5 = Child.add.link base ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 10#5 = s.reg 2#5 ∧
    t.reg 11#5 = s.reg 2#5 + 144#64 ∧
    t.reg 12#5 = s.reg 2#5 + 240#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.mem = s.mem := by
  obtain ⟨src,dst,res,out,key,num,mem,sp,site⟩ := addArgs_effect s
  have atCall : (execute addArgs s).pc = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,link,st,a,b,c,m,d,f,g⟩ := Child.add.effect base (execute addArgs s) atCall
  refine ⟨dest,link,st.trans sp,a.trans src,b.trans dst,c.trans res,d.trans out,f.trans key,g.trans num,m.trans mem⟩

theorem add_path (entry s : CPU) (pc : s.pc = entry.pc + 144#64)
    (code : Loaded (imagesAt entry) s.mem) (exec : Executable entry s) :
    Replay (imagesAt entry) s (addTrace s) (addEntry s) := by
  obtain ⟨src,dst,res,out,key,num,mem,sp,site⟩ := addArgs_effect s
  have atCall : (execute addArgs s).pc = entry.pc + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := fragment_replay (fragments entry).2.2.2.2.2.2.2.2.2.2.1 pc code exec
    (by rw [addArgs_bytes];exact ⟨rfl,rfl,rfl,trivial⟩)
  exact run.append (Child.add.replay atCall (run.keeps_code code) (run.keeps_exec exec))

end Crypto.BlsAggregateKeys.RISCV64
