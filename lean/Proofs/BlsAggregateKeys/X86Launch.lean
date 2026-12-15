import Proofs.BlsAggregateKeys.X86Args
import Proofs.BlsAggregateKeys.X86CaptureTrace

namespace Crypto.BlsAggregateKeys.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

def validateEntry (base : Val) (s : Cpu) := Child.validate.entered base (execute validateArgs s)
def validateTrace (s : Cpu) := parentTrace validateArgs s ++ Child.validate.events (execute validateArgs s)

theorem validate_entry (base : Val) (s : Cpu)
    (pc : s.rip = base + 207#64) (live : s.ms = none) :
    let t := validateEntry base s
    t.rip = Child.validate.receiver base ∧ t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    t.regs.get .rdi = s.regs.get .r12 ∧
    t.regs.get .rsi = s.regs.get .rsp + 144#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) (Child.validate.link base) ∧ t.ms = none := by
  obtain ⟨src,dst,out,key,num,mem,sp,site,ok⟩ := validateArgs_effect s live
  have atCall : (execute validateArgs s).rip = base + BitVec.ofNat 64 Child.validate.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,st,a,b,c,d,f,g,m,l⟩ := Child.validate.effect base (execute validateArgs s)
  refine ⟨dest,?_,a.trans src,b.trans dst,d.trans out,f.trans key,g.trans num, ?_,l.trans ok⟩
  · rw [validateEntry,st,sp]
  · rw [validateEntry,m,mem,sp]

theorem validate_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base + 207#64)
    (live : s.ms = none) (target : canonical (Child.validate.receiver base) = true)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (mainFamily base) a s (validateTrace s) (validateEntry base s) := by
  obtain ⟨src,dst,out,key,num,mem,sp,site,ok⟩ := validateArgs_effect s live
  have atCall : (execute validateArgs s).rip = base + BitVec.ofNat 64 Child.validate.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := fragment_replay fragments.2.2.1 pc code auth
    (by rw [validateArgs_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) ok
  exact run.append (Child.validate.replay atCall ok target
    (run.keeps_code ⟨auth.code,auth.separate⟩ code) auth (by rw [sp];exact write))

def addEntry (base : Val) (s : Cpu) := Child.add.entered base (execute addArgs s)
def addTrace (s : Cpu) := parentTrace addArgs s ++ Child.add.events (execute addArgs s)

theorem add_entry (base : Val) (s : Cpu)
    (pc : s.rip = base + 232#64) (live : s.ms = none) :
    let t := addEntry base s
    t.rip = Child.add.receiver base ∧ t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    t.regs.get .rdi = s.regs.get .rsp ∧
    t.regs.get .rsi = s.regs.get .rsp + 144#64 ∧
    t.regs.get .rdx = s.regs.get .rsp + 288#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) (Child.add.link base) ∧ t.ms = none := by
  obtain ⟨src,dst,res,out,key,num,mem,sp,site,ok⟩ := addArgs_effect s live
  have atCall : (execute addArgs s).rip = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  obtain ⟨dest,st,a,b,c,d,f,g,m,l⟩ := Child.add.effect base (execute addArgs s)
  refine ⟨dest,?_,a.trans src,b.trans dst,c.trans res,d.trans out,f.trans key,g.trans num, ?_,l.trans ok⟩
  · rw [addEntry,st,sp]
  · rw [addEntry,m,mem,sp]

theorem add_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base + 232#64)
    (live : s.ms = none) (target : canonical (Child.add.receiver base) = true)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (mainFamily base) a s (addTrace s) (addEntry base s) := by
  obtain ⟨src,dst,res,out,key,num,mem,sp,site,ok⟩ := addArgs_effect s live
  have atCall : (execute addArgs s).rip = base + BitVec.ofNat 64 Child.add.site := by
    rw [site,pc,BitVec.add_assoc];rfl
  have run := fragment_replay fragments.2.2.2.2.2.1 pc code auth
    (by rw [addArgs_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) ok
  exact run.append (Child.add.replay atCall ok target
    (run.keeps_code ⟨auth.code,auth.separate⟩ code) auth (by rw [sp];exact write))

end Crypto.BlsAggregateKeys.X86_64
