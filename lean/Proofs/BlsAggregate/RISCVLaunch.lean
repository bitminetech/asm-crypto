import Proofs.BlsAggregate.RISCVCalls
import Proofs.BlsAggregate.RISCVArgs

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.RISCV64 (Addr)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsAggregate.Image

theorem chain {base : Addr} {s t u : CPU} {a b}
    (l : Replay riscvInstructions base s a t) (r : Replay riscvInstructions base t b u) :
    Replay riscvInstructions base s (a ++ b) u := by
  induction l with
  | nil => exact r
  | step read data _ ih => exact .step read data (ih r)

def parseEntry (s : CPU) := Child.parse.entered (execute parseArgs s)
def parseTrace (s : CPU) := observations parseArgs s ++ Child.parse.events (execute parseArgs s)

theorem parse_entry (base : Addr) (s : CPU)
    (pc : s.pc = base + 186#64) :
    let t := parseEntry s
    t.pc = Child.parse.receiver base ∧ t.reg 1#5 = Child.parse.link base ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 10#5 = s.reg 19#5 ∧
    t.reg 11#5 = s.reg 2#5 + 288#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.mem = s.mem := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site⟩ := parseArgs_effect s
  have atCall : (execute parseArgs s).pc = base + BitVec.ofNat 64 Child.parse.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,link,st,b0,b1,b2,m,q0,q1,q2,q3,q4⟩ := Child.parse.effect base (execute parseArgs s) atCall
  refine ⟨dest,link,st.trans sp,b0.trans a0,b1.trans a1,
    q0.trans p0,q1.trans p1,q2.trans p2,q3.trans p3,q4.trans p4,
    m.trans mem⟩

theorem parse_path (base : Addr) (s : CPU) (pc : s.pc = base + 186#64)
    (code : Loaded riscvInstructions base s.mem) (rights : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (parseTrace s) (parseEntry s) := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site⟩ := parseArgs_effect s
  have atCall : (execute parseArgs s).pc = base + BitVec.ofNat 64 Child.parse.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := fragment_replay (ops := parseArgs) (off := 186) (by decide +kernel) pc code rights
    (by rw [parseArgs_bytes];exact ⟨rfl,rfl,trivial⟩)
  exact chain run (Child.parse.replay (s := (execute parseArgs s)) atCall (by rw [mem];exact code)
    ⟨rights.align,by rw [mem];exact rights.executable⟩)

def addEntry (s : CPU) := Child.add.entered (execute addArgs s)
def addTrace (s : CPU) := observations addArgs s ++ Child.add.events (execute addArgs s)

theorem add_entry (base : Addr) (s : CPU)
    (pc : s.pc = base + 196#64) :
    let t := addEntry s
    t.pc = Child.add.receiver base ∧ t.reg 1#5 = Child.add.link base ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 10#5 = s.reg 21#5 ∧
    t.reg 11#5 = s.reg 2#5 + 288#64 ∧
    t.reg 12#5 = s.reg 22#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.mem = s.mem := by
  obtain ⟨a0,a1,a2,p0,p1,p2,p3,p4,mem,sp,site⟩ := addArgs_effect s
  have atCall : (execute addArgs s).pc = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,link,st,b0,b1,b2,m,q0,q1,q2,q3,q4⟩ := Child.add.effect base (execute addArgs s) atCall
  refine ⟨dest,link,st.trans sp,b0.trans a0,b1.trans a1,b2.trans a2,
    q0.trans p0,q1.trans p1,q2.trans p2,q3.trans p3,q4.trans p4,
    m.trans mem⟩

theorem add_path (base : Addr) (s : CPU) (pc : s.pc = base + 196#64)
    (code : Loaded riscvInstructions base s.mem) (rights : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (addTrace s) (addEntry s) := by
  obtain ⟨a0,a1,a2,p0,p1,p2,p3,p4,mem,sp,site⟩ := addArgs_effect s
  have atCall : (execute addArgs s).pc = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := fragment_replay (ops := addArgs) (off := 196) (by decide +kernel) pc code rights
    (by rw [addArgs_bytes];exact ⟨rfl,rfl,rfl,trivial⟩)
  exact chain run (Child.add.replay (s := (execute addArgs s)) atCall (by rw [mem];exact code)
    ⟨rights.align,by rw [mem];exact rights.executable⟩)

def compressEntry (s : CPU) := Child.compress.entered (execute compressArgs s)
def compressTrace (s : CPU) := observations compressArgs s ++ Child.compress.events (execute compressArgs s)

theorem compress_entry (base : Addr) (s : CPU)
    (pc : s.pc = base + 222#64) :
    let t := compressEntry s
    t.pc = Child.compress.receiver base ∧ t.reg 1#5 = Child.compress.link base ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 10#5 = s.reg 21#5 ∧
    t.reg 11#5 = s.reg 18#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.mem = s.mem := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site⟩ := compressArgs_effect s
  have atCall : (execute compressArgs s).pc = base + BitVec.ofNat 64 Child.compress.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,link,st,b0,b1,b2,m,q0,q1,q2,q3,q4⟩ := Child.compress.effect base (execute compressArgs s) atCall
  refine ⟨dest,link,st.trans sp,b0.trans a0,b1.trans a1,
    q0.trans p0,q1.trans p1,q2.trans p2,q3.trans p3,q4.trans p4,
    m.trans mem⟩

theorem compress_path (base : Addr) (s : CPU) (pc : s.pc = base + 222#64)
    (code : Loaded riscvInstructions base s.mem) (rights : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (compressTrace s) (compressEntry s) := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site⟩ := compressArgs_effect s
  have atCall : (execute compressArgs s).pc = base + BitVec.ofNat 64 Child.compress.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := fragment_replay (ops := compressArgs) (off := 222) (by decide +kernel) pc code rights
    (by rw [compressArgs_bytes];exact ⟨rfl,rfl,trivial⟩)
  exact chain run (Child.compress.replay (s := (execute compressArgs s)) atCall (by rw [mem];exact code)
    ⟨rights.align,by rw [mem];exact rights.executable⟩)

#print axioms chain
#print axioms parse_entry
#print axioms parse_path
#print axioms add_entry
#print axioms add_path
#print axioms compress_entry
#print axioms compress_path

end Crypto.BlsAggregate.RISCV64
