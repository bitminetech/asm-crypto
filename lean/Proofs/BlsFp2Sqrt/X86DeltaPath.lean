import Proofs.BlsFp2Sqrt.X86Midpoint
import Proofs.BlsFp2Sqrt.X86Select

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)

theorem load_observes (s : Cpu) (d r : GPR) (off : Val) (n : Nat) :
    wrapperObserves s (load d r off n) = some [⟨false,s.regs.get r+off,8⟩] := by
  simp [load,source,wrapperObserves,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset]

theorem store_observes (s : Cpu) (d r : GPR) (off : Val) (n : Nat) :
    wrapperObserves s (store d r off n) = some [⟨true,s.regs.get d+off,8⟩] := by
  simp [store,source,wrapperObserves,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset]

def deltaEvents (pc rsp rbp : Val) (i : Nat) : List Event :=
  [(pc, load .rdx .rbp (BitVec.ofNat 64 (8 * i)) 4, [⟨false, rbp+BitVec.ofNat 64 (8 * i), 8⟩]),
    (pc+4#64,load .rsi .rsp (BitVec.ofNat 64 (48+8 * i)) 5,[⟨false,rsp+BitVec.ofNat 64 (48+8 * i),8⟩]),
    (pc+9#64,cmove .rsi .rdx,[]),
    (pc+13#64,store .rsp .rsi (BitVec.ofNat 64 (48+8 * i)) 5,[⟨true,rsp+BitVec.ofNat 64 (48+8 * i),8⟩])]

structure DeltaGrants (authority : Authority) (s : Cpu) (i : Nat) : Prop where
  readInput : DataPermitted authority ⟨false,s.regs.get .rbp+BitVec.ofNat 64 (8 * i),8⟩
  readWork : DataPermitted authority ⟨false,s.regs.get .rsp+BitVec.ofNat 64 (48+8 * i),8⟩
  writeWork : DataPermitted authority ⟨true,s.regs.get .rsp+BitVec.ofNat 64 (48+8 * i),8⟩

set_option maxRecDepth 18000 in
theorem delta_allowed {base : Val} (c : Invocation base) {s : Cpu} (i off : Nat)
    (pc : s.rip = base+BitVec.ofNat 64 off) (live : s.ms = none) (grants : DeltaGrants c.authority s i)
    (fits : off+18 ≤ byteLength instructionBytes) :
    AllowedPacket base c.authority off (selectDeltaWord i) s (deltaEvents s.rip (s.regs.get .rsp) (s.regs.get .rbp) i)
      (execute (selectDeltaWord i) s) := by
  let left := BitVec.ofNat 64 (8 * i)
  let right := BitVec.ofNat 64 (48+8 * i)
  let a := step (load .rdx .rbp left 4) s
  let b := step (load .rsi .rsp right 5) a
  let d := step (cmove .rsi .rdx) b
  have ea := read_step s .rdx .rbp left 4 live
  have aLive : a.ms = none := (congrArg Cpu.ms ea).trans live
  have eb := read_step a .rsi .rsp right 5 aLive
  have bLive : b.ms = none := (congrArg Cpu.ms eb).trans aLive
  have ed := cmove_step b .rsi .rdx bLive
  have dLive : d.ms = none := (congrArg Cpu.ms ed).trans bLive
  have pa : a.rip = s.rip+4#64 := congrArg Cpu.rip ea
  have pb : b.rip = s.rip+9#64 := by
    have atB := congrArg Cpu.rip eb
    change b.rip = a.rip+5#64 at atB
    rw [pa, BitVec.add_assoc] at atB
    exact atB
  have pd : d.rip = s.rip+13#64 := by
    have atD := congrArg Cpu.rip ed
    change d.rip = b.rip+4#64 at atD
    rw [pb, BitVec.add_assoc] at atD
    exact atD
  have aSp : a.regs.get .rsp = s.regs.get .rsp := by
    change a = _ at ea
    rw [ea]
    exact Regs.get_set_ne _ .rdx .rsp _ (by decide)
  have bSp : b.regs.get .rsp = a.regs.get .rsp := by
    change b = _ at eb
    rw [eb]
    exact Regs.get_set_ne _ .rsi .rsp _ (by decide)
  have dSp : d.regs.get .rsp = s.regs.get .rsp := by
    change d = _ at ed
    rw [ed]
    exact (Regs.get_set_ne _ .rsi .rsp _ (by decide)).trans (bSp.trans aSp)
  have span (n : Nat) (h : n ≤ 18) : off+n ≤ byteLength instructionBytes := by omega
  have pos (n : Nat) : s.rip+BitVec.ofNat 64 n = base+BitVec.ofNat 64 (off+n) := by rw [pc,BitVec.ofNat_add,BitVec.add_assoc]
  have ra : ∀ x ∈ ([⟨false,s.regs.get .rbp+left,8⟩] : List DataAccess), DataPermitted c.authority x :=
    fun _ h => (List.mem_singleton.mp h).symm ▸ grants.readInput
  have rb : ∀ x ∈ ([⟨false,a.regs.get .rsp+right,8⟩] : List DataAccess), DataPermitted c.authority x := by
    rw [aSp]
    exact fun _ h => (List.mem_singleton.mp h).symm ▸ grants.readWork
  have wd : ∀ x ∈ ([⟨true,d.regs.get .rsp+right,8⟩] : List DataAccess), DataPermitted c.authority x := by
    rw [dSp]
    exact fun _ h => (List.mem_singleton.mp h).symm ▸ grants.writeWork
  have one := permitted_step c (pd.trans (pos 13)) dLive (store_observes d .rsp .rsi right 5) wd (span 18 (by decide))
    (show AllowedPacket base c.authority (off+18) [] (step (store .rsp .rsi right 5) d) []
      (step (store .rsp .rsi right 5) d) from ⟨rfl,rfl⟩)
  have two := permitted_step c (pb.trans (pos 9)) bLive (i := cmove .rsi .rdx) rfl (by simp) (span 13 (by decide)) one
  have three := permitted_step c (pa.trans (pos 4)) aLive (load_observes a .rsi .rsp right 5) rb (span 9 (by decide)) two
  have four := permitted_step c pc live (load_observes s .rdx .rbp left 4) ra (span 4 (by decide)) three
  rw [pa,pb,pd,aSp,dSp] at four
  exact four

end Crypto.BlsFp2Sqrt.X86_64
