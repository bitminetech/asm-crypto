import Proofs.BlsAggregate.ARMCalls
import Proofs.BlsAggregate.ARMArgs

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def parseEntry (s : State) := Child.parse.entered (runDecoded parseArgs s)
def parseTrace (s : State) := decodedEvents parseArgs s ++ Child.parse.events (runDecoded parseArgs s)

theorem parse_entry (base : Address) (s : State)
    (pc : s.pc = base + 188#64) :
    let t := parseEntry s
    t.pc = Child.parse.receiver base ∧ t.readReg64 .lr = Child.parse.link base ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = s.readReg64 .x21 ∧
    t.readReg64 .x1 = s.sp + 288#64 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.mem = s.mem ∧ t.status = s.status := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := parseArgs_effect s
  have atCall : (runDecoded parseArgs s).pc = base + BitVec.ofNat 64 Child.parse.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,link,st,b0,b1,b2,q0,q1,q2,q3,q4,m,l⟩ := Child.parse.effect base (runDecoded parseArgs s) atCall
  refine ⟨dest,link,st.trans sp,b0.trans a0,b1.trans a1,
    q0.trans p0,q1.trans p1,q2.trans p2,q3.trans p3,q4.trans p4,
    m.trans mem,l.trans ok⟩

theorem parse_path (base : Address) (s : State) (pc : s.pc = base + 188#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (parseTrace s) (parseEntry s) := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := parseArgs_effect s
  have atCall : (runDecoded parseArgs s).pc = base + BitVec.ofNat 64 Child.parse.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := segment (off := 188) (ops := parseArgs) (by decide +kernel) pc code (ok.trans live)
  exact run.append (Child.parse.replay atCall (run.keeps_code code) (ok.trans live))

def addEntry (s : State) := Child.add.entered (runDecoded addArgs s)
def addTrace (s : State) := decodedEvents addArgs s ++ Child.add.events (runDecoded addArgs s)

theorem add_entry (base : Address) (s : State)
    (pc : s.pc = base + 204#64) :
    let t := addEntry s
    t.pc = Child.add.receiver base ∧ t.readReg64 .lr = Child.add.link base ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = s.readReg64 .x23 ∧
    t.readReg64 .x1 = s.sp + 288#64 ∧
    t.readReg64 .x2 = s.readReg64 .x24 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.mem = s.mem ∧ t.status = s.status := by
  obtain ⟨a0,a1,a2,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := addArgs_effect s
  have atCall : (runDecoded addArgs s).pc = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,link,st,b0,b1,b2,q0,q1,q2,q3,q4,m,l⟩ := Child.add.effect base (runDecoded addArgs s) atCall
  refine ⟨dest,link,st.trans sp,b0.trans a0,b1.trans a1,b2.trans a2,
    q0.trans p0,q1.trans p1,q2.trans p2,q3.trans p3,q4.trans p4,
    m.trans mem,l.trans ok⟩

theorem add_path (base : Address) (s : State) (pc : s.pc = base + 204#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (addTrace s) (addEntry s) := by
  obtain ⟨a0,a1,a2,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := addArgs_effect s
  have atCall : (runDecoded addArgs s).pc = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := segment (off := 204) (ops := addArgs) (by decide +kernel) pc code (ok.trans live)
  exact run.append (Child.add.replay atCall (run.keeps_code code) (ok.trans live))

def compressEntry (s : State) := Child.compress.entered (runDecoded compressArgs s)
def compressTrace (s : State) := decodedEvents compressArgs s ++ Child.compress.events (runDecoded compressArgs s)

theorem compress_entry (base : Address) (s : State)
    (pc : s.pc = base + 244#64) :
    let t := compressEntry s
    t.pc = Child.compress.receiver base ∧ t.readReg64 .lr = Child.compress.link base ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = s.readReg64 .x23 ∧
    t.readReg64 .x1 = s.readReg64 .x20 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.mem = s.mem ∧ t.status = s.status := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := compressArgs_effect s
  have atCall : (runDecoded compressArgs s).pc = base + BitVec.ofNat 64 Child.compress.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,link,st,b0,b1,b2,q0,q1,q2,q3,q4,m,l⟩ := Child.compress.effect base (runDecoded compressArgs s) atCall
  refine ⟨dest,link,st.trans sp,b0.trans a0,b1.trans a1,
    q0.trans p0,q1.trans p1,q2.trans p2,q3.trans p3,q4.trans p4,
    m.trans mem,l.trans ok⟩

theorem compress_path (base : Address) (s : State) (pc : s.pc = base + 244#64)
    (code : (wrapper base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (compressTrace s) (compressEntry s) := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := compressArgs_effect s
  have atCall : (runDecoded compressArgs s).pc = base + BitVec.ofNat 64 Child.compress.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := segment (off := 244) (ops := compressArgs) (by decide +kernel) pc code (ok.trans live)
  exact run.append (Child.compress.replay atCall (run.keeps_code code) (ok.trans live))

#print axioms parse_entry
#print axioms parse_path
#print axioms add_entry
#print axioms add_path
#print axioms compress_entry
#print axioms compress_path

end Crypto.BlsAggregate.ARM64
