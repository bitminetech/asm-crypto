import Proofs.BlsFp2Sqrt.X86Imaginary
import Proofs.BlsFp2Sqrt.X86RootStore

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (move move_effect)
open Crypto.Keccak256 (byteLength)

def readRoot0 (i : Nat) := load .rax .rsp (BitVec.ofNat 64 (96+8 * i)) (if i < 4 then 5 else 8)
def readRoot1 (i : Nat) := load .rdx .rsp (BitVec.ofNat 64 (144+8 * i)) 8
def writeRoot0 (i : Nat) := store .rbx .rax (BitVec.ofNat 64 (8 * i)) (if i = 0 then 3 else 4)
def writeRoot1 (i : Nat) := store .rbx .rdx (BitVec.ofNat 64 (48+8 * i)) 4

def rootEvents (pc sp dst : Val) (i : Nat) : List Event :=
  let len := (readRoot0 i).len
  [(pc,readRoot0 i,[⟨false,sp+BitVec.ofNat 64 (96+8 * i),8⟩]),
    (pc+BitVec.ofNat 64 len,readRoot1 i,[⟨false,sp+BitVec.ofNat 64 (144+8 * i),8⟩]),
    (pc+BitVec.ofNat 64 (len+8),move .rsi .rax,[]),
    (pc+BitVec.ofNat 64 (len+11),cmove .rax .rdx,[]),
    (pc+BitVec.ofNat 64 (len+15),cmove .rdx .rsi,[]),
    (pc+BitVec.ofNat 64 (len+19),writeRoot0 i,[⟨true,dst+BitVec.ofNat 64 (8 * i),8⟩]),
    (pc+BitVec.ofNat 64 (len+19+(writeRoot0 i).len),writeRoot1 i,[⟨true,dst+BitVec.ofNat 64 (48+8 * i),8⟩])]

structure RootGrants (auth : Authority) (s : Cpu) (i : Nat) : Prop where
  read0 : DataPermitted auth ⟨false,s.regs.get .rsp+BitVec.ofNat 64 (96+8 * i),8⟩
  read1 : DataPermitted auth ⟨false,s.regs.get .rsp+BitVec.ofNat 64 (144+8 * i),8⟩
  write0 : DataPermitted auth ⟨true,s.regs.get .rbx+BitVec.ofNat 64 (8 * i),8⟩
  write1 : DataPermitted auth ⟨true,s.regs.get .rbx+BitVec.ofNat 64 (48+8 * i),8⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem root_allowed {base : Val} (c : Invocation base) {s : Cpu} (i off : Nat)
    (pc : s.rip = base+BitVec.ofNat 64 off) (live : s.ms = none) (grants : RootGrants c.authority s i)
    (fits : off+((rootWord i).map Instr.len).sum ≤ byteLength instructionBytes) :
    AllowedPacket base c.authority off (rootWord i) s (rootEvents s.rip (s.regs.get .rsp) (s.regs.get .rbx) i)
      (execute (rootWord i) s) := by
  let L := (readRoot0 i).len
  let N := (writeRoot0 i).len
  let a := step (readRoot0 i) s
  let b := step (readRoot1 i) a
  let m := step (move .rsi .rax) b
  let e := step (cmove .rax .rdx) m
  let f := step (cmove .rdx .rsi) e
  let g := step (writeRoot0 i) f
  have AS := read_step s .rax .rsp (BitVec.ofNat 64 (96+8 * i)) L live
  have lA : a.ms = none := (congrArg Cpu.ms AS).trans live
  have BS := read_step a .rdx .rsp (BitVec.ofNat 64 (144+8 * i)) 8 lA
  have lB : b.ms = none := (congrArg Cpu.ms BS).trans lA
  have MS := move_effect b .rsi .rax lB
  have lM : m.ms = none := (congrArg Cpu.ms MS).trans lB
  have ES := cmove_step m .rax .rdx lM
  have lE : e.ms = none := (congrArg Cpu.ms ES).trans lM
  have FS := cmove_step e .rdx .rsi lE
  have lF : f.ms = none := (congrArg Cpu.ms FS).trans lE
  have GS := write_step f .rbx .rax (BitVec.ofNat 64 (8 * i)) N lF
  have lG : g.ms = none := (congrArg Cpu.ms GS).trans lF
  have pA : a.rip = s.rip+BitVec.ofNat 64 L := congrArg Cpu.rip AS
  have pB : b.rip = s.rip+BitVec.ofNat 64 (L+8) := by
    change b = _ at BS
    rw [BS]
    change a.rip+8#64 = _
    rw [pA,BitVec.ofNat_add,BitVec.add_assoc]
  have pM : m.rip = s.rip+BitVec.ofNat 64 (L+11) := by
    change m = _ at MS
    rw [MS]
    change b.rip+3#64 = _
    rw [pB,BitVec.add_assoc,← BitVec.ofNat_add]
  have pE : e.rip = s.rip+BitVec.ofNat 64 (L+15) := by
    change e = _ at ES
    rw [ES]
    change m.rip+4#64 = _
    rw [pM,BitVec.add_assoc,← BitVec.ofNat_add]
  have pF : f.rip = s.rip+BitVec.ofNat 64 (L+19) := by
    change f = _ at FS
    rw [FS]
    change e.rip+4#64 = _
    rw [pE,BitVec.add_assoc,← BitVec.ofNat_add]
  have pG : g.rip = s.rip+BitVec.ofNat 64 (L+19+N) := by
    change g = _ at GS
    rw [GS]
    change f.rip+BitVec.ofNat 64 N = _
    rw [pF,BitVec.add_assoc,← BitVec.ofNat_add]
  have stackA : a.regs.get .rsp = s.regs.get .rsp := by
    change a = _ at AS
    rw [AS,Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
  have bxA : a.regs.get .rbx = s.regs.get .rbx := by
    change a = _ at AS
    rw [AS,Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbx)]
  have bxB : b.regs.get .rbx = a.regs.get .rbx := by
    change b = _ at BS
    rw [BS,Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rbx)]
  have bxM : m.regs.get .rbx = b.regs.get .rbx := by
    change m = _ at MS
    rw [MS,Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rbx)]
  have bxE : e.regs.get .rbx = m.regs.get .rbx := by
    change e = _ at ES
    rw [ES,Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbx)]
  have bxF : f.regs.get .rbx = s.regs.get .rbx := by
    change f = _ at FS
    rw [FS,Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rbx),bxE,bxM,bxB,bxA]
  have bxG : g.regs.get .rbx = s.regs.get .rbx := (congrArg (fun u : Cpu => u.regs.get .rbx) GS).trans bxF
  have distance : ((rootWord i).map Instr.len).sum = L+19+N+4 := by
    simp only [rootWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    change L + (8+(3+(4+(4+(N+(4+0)))))) = _
    omega
  have bound (n : Nat) (h : n ≤ L+19+N+4) : off+n ≤ byteLength instructionBytes := by rw [distance] at fits; omega
  have atOff (n : Nat) : s.rip+BitVec.ofNat 64 n = base+BitVec.ofNat 64 (off+n) := by
    rw [pc,BitVec.ofNat_add,BitVec.add_assoc]
  have readG : ∀ a ∈ ([⟨true,g.regs.get .rbx+BitVec.ofNat 64 (48+8 * i),8⟩] : List DataAccess), DataPermitted c.authority a := by
    rw [bxG]; exact fun _ h => (List.mem_singleton.mp h).symm ▸ grants.write1
  have readF : ∀ a ∈ ([⟨true,f.regs.get .rbx+BitVec.ofNat 64 (8 * i),8⟩] : List DataAccess), DataPermitted c.authority a := by
    rw [bxF]; exact fun _ h => (List.mem_singleton.mp h).symm ▸ grants.write0
  have readA : ∀ u ∈ ([⟨false,a.regs.get .rsp+BitVec.ofNat 64 (144+8 * i),8⟩] : List DataAccess), DataPermitted c.authority u := by
    rw [stackA]; exact fun _ h => (List.mem_singleton.mp h).symm ▸ grants.read1
  have readS : ∀ u ∈ ([⟨false,s.regs.get .rsp+BitVec.ofNat 64 (96+8 * i),8⟩] : List DataAccess), DataPermitted c.authority u :=
    fun _ h => (List.mem_singleton.mp h).symm ▸ grants.read0
  have last := permitted_step c ((pG.trans (atOff (L+19+N)))) lG (store_observes g .rbx .rdx (BitVec.ofNat 64 (48+8 * i)) 4) readG
    (by show off+(L+19+N)+4 ≤ _; rw [Nat.add_assoc]; exact bound _ (by omega))
    (show AllowedPacket base c.authority (off+(L+19+N)+4) [] (step (writeRoot1 i) g) []
      (step (writeRoot1 i) g) from ⟨rfl,rfl⟩)
  have penultimate := permitted_step c (pF.trans (atOff (L+19))) lF (store_observes f .rbx .rax (BitVec.ofNat 64 (8 * i)) N) readF
    (by show off+(L+19)+N ≤ _; rw [Nat.add_assoc]; exact bound _ (by omega)) (by simpa only [Nat.add_assoc] using last)
  have secondMove := permitted_step c (pE.trans (atOff (L+15))) lE (i := cmove .rdx .rsi) (data := []) rfl (by simp)
    (by show off+(L+15)+4 ≤ _; rw [Nat.add_assoc]; exact bound (L+19) (by omega)) (by simpa only [Nat.add_assoc] using penultimate)
  have firstMove := permitted_step c (pM.trans (atOff (L+11))) lM (i := cmove .rax .rdx) (data := []) rfl (by simp)
    (by show off+(L+11)+4 ≤ _; rw [Nat.add_assoc]; exact bound (L+15) (by omega)) (by simpa only [Nat.add_assoc] using secondMove)
  have saved := permitted_step c (pB.trans (atOff (L+8))) lB (i := move .rsi .rax) (data := []) rfl (by simp)
    (by show off+(L+8)+3 ≤ _; rw [Nat.add_assoc]; exact bound (L+11) (by omega)) (by simpa only [Nat.add_assoc] using firstMove)
  have high := permitted_step c (pA.trans (atOff L)) lA (load_observes a .rdx .rsp (BitVec.ofNat 64 (144+8 * i)) 8) readA
    (by show off+L+8 ≤ _; rw [Nat.add_assoc]; exact bound _ (by omega)) (by simpa only [Nat.add_assoc] using saved)
  have low := permitted_step c pc live (load_observes s .rax .rsp (BitVec.ofNat 64 (96+8 * i)) L) readS
    (bound L (by omega)) high
  rw [pA,pB,pM,pE,pF,pG,stackA,bxF,bxG] at low
  exact low

end Crypto.BlsFp2Sqrt.X86_64
