import Proofs.BlsAggregate.X86Calls
import Proofs.BlsAggregate.X86Args

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000
namespace Crypto.BlsAggregate.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)

def parseEntry (base : Val) (s : Cpu) := Child.parse.entered base (execute parseArgs s)
def parseTrace (s : Cpu) := parentTrace parseArgs s ++ Child.parse.events (execute parseArgs s)

theorem parse_entry (base : Val) (s : Cpu)
    (pc : s.rip = base + 354#64) (live : s.ms = none) :
    let t := parseEntry base s
    t.rip = Child.parse.receiver base ∧ t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    t.regs.get .rdi = s.regs.get .r12 ∧
    t.regs.get .rsi = s.regs.get .rsp + 288#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) (Child.parse.link base) ∧ t.ms = none := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := parseArgs_effect s live
  have atCall : (execute parseArgs s).rip = base + BitVec.ofNat 64 Child.parse.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,st,b0,b1,b2,q0,q1,q2,q3,q4,m,l⟩ := Child.parse.effect base (execute parseArgs s)
  refine ⟨dest,?_,b0.trans a0,b1.trans a1,
    q0.trans p0,q1.trans p1,q2.trans p2,q3.trans p3,q4.trans p4,
    ?_,l.trans ok⟩
  · rw [parseEntry,st,sp]
  · rw [parseEntry,m,mem,sp]

theorem parse_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base + 354#64)
    (live : s.ms = none) (target : canonical (Child.parse.receiver base) = true)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (mainFamily base) a s (parseTrace s) (parseEntry base s) := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := parseArgs_effect s live
  have atCall : (execute parseArgs s).rip = base + BitVec.ofNat 64 Child.parse.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := fragment_replay (ops := parseArgs) (off := 354) (by decide +kernel) pc code auth
    (by rw [parseArgs_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) ok
  exact run.append (Child.parse.replay atCall ok target
    (run.keeps_code ⟨auth.code,auth.separate⟩ code) auth (by rw [sp];exact write))

def addEntry (base : Val) (s : Cpu) := Child.add.entered base (execute addArgs s)
def addTrace (s : Cpu) := parentTrace addArgs s ++ Child.add.events (execute addArgs s)

theorem add_entry (base : Val) (s : Cpu)
    (pc : s.rip = base + 375#64) (live : s.ms = none) :
    let t := addEntry base s
    t.rip = Child.add.receiver base ∧ t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    t.regs.get .rdi = s.regs.get .r14 ∧
    t.regs.get .rsi = s.regs.get .rsp + 288#64 ∧
    t.regs.get .rdx = s.regs.get .r15 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) (Child.add.link base) ∧ t.ms = none := by
  obtain ⟨a0,a1,a2,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := addArgs_effect s live
  have atCall : (execute addArgs s).rip = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,st,b0,b1,b2,q0,q1,q2,q3,q4,m,l⟩ := Child.add.effect base (execute addArgs s)
  refine ⟨dest,?_,b0.trans a0,b1.trans a1,b2.trans a2,
    q0.trans p0,q1.trans p1,q2.trans p2,q3.trans p3,q4.trans p4,
    ?_,l.trans ok⟩
  · rw [addEntry,st,sp]
  · rw [addEntry,m,mem,sp]

theorem add_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base + 375#64)
    (live : s.ms = none) (target : canonical (Child.add.receiver base) = true)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (mainFamily base) a s (addTrace s) (addEntry base s) := by
  obtain ⟨a0,a1,a2,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := addArgs_effect s live
  have atCall : (execute addArgs s).rip = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := fragment_replay (ops := addArgs) (off := 375) (by decide +kernel) pc code auth
    (by rw [addArgs_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) ok
  exact run.append (Child.add.replay atCall ok target
    (run.keeps_code ⟨auth.code,auth.separate⟩ code) auth (by rw [sp];exact write))

def compressEntry (base : Val) (s : Cpu) := Child.compress.entered base (execute compressArgs s)
def compressTrace (s : Cpu) := parentTrace compressArgs s ++ Child.compress.events (execute compressArgs s)

theorem compress_entry (base : Val) (s : Cpu)
    (pc : s.rip = base + 407#64) (live : s.ms = none) :
    let t := compressEntry base s
    t.rip = Child.compress.receiver base ∧ t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    t.regs.get .rdi = s.regs.get .r14 ∧
    t.regs.get .rsi = s.regs.get .rbp ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) (Child.compress.link base) ∧ t.ms = none := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := compressArgs_effect s live
  have atCall : (execute compressArgs s).rip = base + BitVec.ofNat 64 Child.compress.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,st,b0,b1,b2,q0,q1,q2,q3,q4,m,l⟩ := Child.compress.effect base (execute compressArgs s)
  refine ⟨dest,?_,b0.trans a0,b1.trans a1,
    q0.trans p0,q1.trans p1,q2.trans p2,q3.trans p3,q4.trans p4,
    ?_,l.trans ok⟩
  · rw [compressEntry,st,sp]
  · rw [compressEntry,m,mem,sp]

theorem compress_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base + 407#64)
    (live : s.ms = none) (target : canonical (Child.compress.receiver base) = true)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (mainFamily base) a s (compressTrace s) (compressEntry base s) := by
  obtain ⟨a0,a1,p0,p1,p2,p3,p4,mem,sp,site,ok⟩ := compressArgs_effect s live
  have atCall : (execute compressArgs s).rip = base + BitVec.ofNat 64 Child.compress.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := fragment_replay (ops := compressArgs) (off := 407) (by decide +kernel) pc code auth
    (by rw [compressArgs_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) ok
  exact run.append (Child.compress.replay atCall ok target
    (run.keeps_code ⟨auth.code,auth.separate⟩ code) auth (by rw [sp];exact write))

#print axioms parse_entry
#print axioms parse_path
#print axioms add_entry
#print axioms add_path
#print axioms compress_entry
#print axioms compress_path

end Crypto.BlsAggregate.X86_64
