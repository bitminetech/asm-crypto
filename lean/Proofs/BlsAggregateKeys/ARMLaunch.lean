import Proofs.BlsAggregateKeys.ARMArgs
import Proofs.BlsAggregateKeys.ARMCaptureTrace

namespace Crypto.BlsAggregateKeys.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def validateEntry (s : State) := Child.validate.entered (runDecoded validateArgs s)
def validateTrace (s : State) := decodedEvents validateArgs s ++ Child.validate.events (runDecoded validateArgs s)

theorem validate_entry (base : Address) (s : State)
    (pc : s.pc = base + 140#64) :
    let t := validateEntry s
    t.pc = Child.validate.receiver base ∧ t.readReg64 .lr = Child.validate.link base ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = s.readReg64 .x21 ∧
    t.readReg64 .x1 = s.sp + 144#64 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.mem = s.mem ∧ t.status = s.status := by
  obtain ⟨src,dst,out,key,num,mem,sp,site,ok⟩ := validateArgs_effect s
  have atCall : (runDecoded validateArgs s).pc = base + BitVec.ofNat 64 Child.validate.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,link,st,a,b,c,d,f,g,m,l⟩ := Child.validate.effect base (runDecoded validateArgs s) atCall
  refine ⟨dest,link,st.trans sp,a.trans src,b.trans dst,d.trans out,f.trans key,g.trans num,m.trans mem,l.trans ok⟩

theorem validate_path (base : Address) (s : State) (pc : s.pc = base + 140#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (validateTrace s) (validateEntry s) := by
  obtain ⟨src,dst,out,key,num,mem,sp,site,ok⟩ := validateArgs_effect s
  have atCall : (runDecoded validateArgs s).pc = base + BitVec.ofNat 64 Child.validate.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := segment fragments.2.2.1 pc code (ok.trans live)
  exact run.append (Child.validate.replay atCall (run.keeps_code code) (ok.trans live))

def addEntry (s : State) := Child.add.entered (runDecoded addArgs s)
def addTrace (s : State) := decodedEvents addArgs s ++ Child.add.events (runDecoded addArgs s)

theorem add_entry (base : Address) (s : State)
    (pc : s.pc = base + 156#64) :
    let t := addEntry s
    t.pc = Child.add.receiver base ∧ t.readReg64 .lr = Child.add.link base ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = s.sp ∧
    t.readReg64 .x1 = s.sp + 144#64 ∧
    t.readReg64 .x2 = s.sp + 288#64 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.mem = s.mem ∧ t.status = s.status := by
  obtain ⟨src,dst,res,out,key,num,mem,sp,site,ok⟩ := addArgs_effect s
  have atCall : (runDecoded addArgs s).pc = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,link,st,a,b,c,d,f,g,m,l⟩ := Child.add.effect base (runDecoded addArgs s) atCall
  refine ⟨dest,link,st.trans sp,a.trans src,b.trans dst,c.trans res,d.trans out,f.trans key,g.trans num,m.trans mem,l.trans ok⟩

theorem add_path (base : Address) (s : State) (pc : s.pc = base + 156#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (addTrace s) (addEntry s) := by
  obtain ⟨src,dst,res,out,key,num,mem,sp,site,ok⟩ := addArgs_effect s
  have atCall : (runDecoded addArgs s).pc = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := segment fragments.2.2.2.2.2.1 pc code (ok.trans live)
  exact run.append (Child.add.replay atCall (run.keeps_code code) (ok.trans live))

end Crypto.BlsAggregateKeys.ARM64
