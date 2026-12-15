import Proofs.BlsG2Add.X86SelectorReplay

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def atWord (s : Cpu) (r : GPR) (off : Val) := s.regs.get r + s.regs.get .rcx + off

def mixed (a b mask : Val) : Val := a ^^^ ((b ^^^ a) &&& mask)

def selectedWordAt (s : Cpu) : Val :=
  let get (r : GPR) (displacement : Val := 0) := s.mem.readSize .q (atWord s r displacement)
  mixed (mixed (mixed (mixed (get .r13) (get .rsp) (s.regs.get .r15)) (get .rsp 768) (s.regs.get .r14))
    (get .rbx) (s.regs.get .r11)) (get .rbp) (s.regs.get .r10)

def selectFront := selectCycle.take 18
def selectTail := selectCycle.drop 18

theorem select_parts : selectCycle = selectFront ++ selectTail := by decide +kernel

structure SelectionBody (s out : Cpu) : Prop where
  memory : out.mem = s.mem.writeSize .q (atWord s .r12 0) (selectedWordAt s)
  kept (r : GPR) : r ≠ .rax → r ≠ .rdx → out.regs.get r = s.regs.get r
  live : out.ms = none
  pc : out.rip = s.rip+66#64

theorem indexed_addr (s : Cpu) (r : GPR) (off : Val) (pc : Val) :
    (indexed r off).addr s pc = atWord s r off := by
  simp [indexed,Ea.addr,Ea.offset,atWord,Scale.toVal,BitVec.add_assoc]

theorem load_indexed (s : Cpu) (d r : GPR) (off : Val) (len : Nat) (running : s.ms = none) :
    step (loadQ d (indexed r off) len) s =
      {s with regs := s.regs.set d (s.mem.readSize .q (atWord s r off)),rip := s.rip+BitVec.ofNat 64 len} := by
  simp [loadQ,step,Cpu.stopped,running,Op.lockIllegal,Operand.locked,Cpu.writeOperand,Cpu.readOperand,Cpu.readMem,
    Cpu.setReg,Cpu.setRip,Value.writeView_q,Value.trunc_q,indexed_addr,show (indexed r off).lock = false from rfl,wellFormed2,Operand.isMem]

theorem store_indexed (s : Cpu) (b r : GPR) (len : Nat) (running : s.ms = none) :
    step (storeQ (indexed b) r len) s =
      {s with mem := s.mem.writeSize .q (atWord s b 0) (s.regs.get r),rip := s.rip+BitVec.ofNat 64 len} := by
  simp [storeQ,step,Cpu.stopped,running,Op.lockIllegal,Operand.locked,Cpu.writeOperand,Cpu.readOperand,Cpu.writeMem,
    Cpu.getReg,Cpu.setRip,Value.trunc_q,indexed_addr,show (indexed b 0#64).lock = false from rfl,wellFormed2,Operand.isMem]

theorem select_with (s : Cpu) (base modifier : GPR) (off : Val) (len : Nat)
    (running : s.ms = none) (maskNotTemporary : modifier ≠ .rdx) :
    let out := execute (selectWith (indexed base off) len modifier) s
    out.regs.get .rax = mixed (s.regs.get .rax) (s.mem.readSize .q (atWord s base off)) (s.regs.get modifier) ∧
    (∀ r, r ≠ .rax → r ≠ .rdx → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip+BitVec.ofNat 64 (len+9) := by
  let load := step (loadQ .rdx (indexed base off) len) s
  let delta := step (xorQ .rdx .rax) load
  let masked := step ⟨.bin .and .q (.reg .rdx) (.reg modifier),3⟩ delta
  have a : load = _ := load_indexed s .rdx base off len running
  have b : delta = _ := step_xor_reg_reg (s := load) (len := 3) .q .rdx .rax (by rw [a]; exact running)
  have c : masked = _ := step_and_reg_reg (s := delta) (len := 3) .q .rdx modifier (by rw [b,a]; exact running)
  have d := step_xor_reg_reg (s := masked) (len := 3) .q .rax .rdx (by rw [c,b,a]; exact running)
  let out := step (xorQ .rax .rdx) masked
  change out.regs.get .rax = _ ∧ (∀ r, r ≠ .rax → r ≠ .rdx → out.regs.get r = s.regs.get r) ∧
    out.mem = _ ∧ out.ms = _ ∧ out.rip = _
  change step (xorQ .rax .rdx) masked = _ at d
  dsimp only [out]
  rw [d,c,b,a]
  simp (config := {decide := true}) [mixed,Regs.get_set_same,Regs.get_set_ne,Ne.symm maskNotTemporary,
    Value.writeView_q,Value.trunc_q,Cpu.getReg,running,BitVec.ofNat_add,BitVec.add_assoc]
  intro r notA notD
  simp [Regs.get_set_ne,Ne.symm notA,Ne.symm notD]

theorem selection_body (s : Cpu) (live : s.ms = none) : SelectionBody s (execute selectFront s) := by
  let a := step (loadQ .rax (indexed .r13) 5) s
  let b := execute (selectWith (indexed .rsp) 4 .r15) a
  let d := execute (selectWith (indexed .rsp 768) 8 .r14) b
  let e := execute (selectWith (indexed .rbx) 4 .r11) d
  let f := execute (selectWith (indexed .rbp) 5 .r10) e
  have aEffect : a = _ := load_indexed s .rax .r13 0 5 live
  obtain ⟨bVal,bKeep,bMem,bLive,bPC⟩ := select_with a .rsp .r15 0 4 (by rw [aEffect]; exact live) (by decide)
  obtain ⟨dVal,dKeep,dMem,dLive,dPC⟩ := select_with b .rsp .r14 768 8 bLive (by decide)
  obtain ⟨eVal,eKeep,eMem,eLive,ePC⟩ := select_with d .rbx .r11 0 4 dLive (by decide)
  obtain ⟨fVal,fKeep,fMem,fLive,fPC⟩ := select_with e .rbp .r10 0 5 eLive (by decide)
  have aKeep (r : GPR) (other : r ≠ .rax) : a.regs.get r = s.regs.get r := by
    rw [aEffect,Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have aMem : a.mem = s.mem := by rw [aEffect]
  have aPC : a.rip = s.rip+5#64 := by rw [aEffect]
  have aVal : a.regs.get .rax = s.mem.readSize .q (atWord s .r13 0) := by rw [aEffect,Regs.get_set_same]
  change b.regs.get .rax = _ at bVal
  change d.regs.get .rax = _ at dVal
  change e.regs.get .rax = _ at eVal
  change f.regs.get .rax = _ at fVal
  have bStable (r : GPR) (h : r ≠ .rax) (k : r ≠ .rdx) : b.regs.get r = s.regs.get r :=
    (bKeep r h k).trans (aKeep r h)
  have dStable (r : GPR) (h : r ≠ .rax) (k : r ≠ .rdx) : d.regs.get r = s.regs.get r :=
    (dKeep r h k).trans (bStable r h k)
  have eStable (r : GPR) (h : r ≠ .rax) (k : r ≠ .rdx) : e.regs.get r = s.regs.get r :=
    (eKeep r h k).trans (dStable r h k)
  have fStable (r : GPR) (h : r ≠ .rax) (k : r ≠ .rdx) : f.regs.get r = s.regs.get r :=
    (fKeep r h k).trans (eStable r h k)
  have value : f.regs.get .rax = selectedWordAt s := by
    rw [fVal,eVal,dVal,bVal,aVal,
      show e.mem = s.mem from eMem.trans (dMem.trans (bMem.trans aMem)),
      show d.mem = s.mem from dMem.trans (bMem.trans aMem),
      show b.mem = s.mem from bMem.trans aMem,aMem]
    unfold atWord selectedWordAt
    rw [eStable .rbp (by decide) (by decide),eStable .rcx (by decide) (by decide),eStable .r10 (by decide) (by decide),
      dStable .rbx (by decide) (by decide),dStable .rcx (by decide) (by decide),dStable .r11 (by decide) (by decide),
      bStable .rsp (by decide) (by decide),bStable .rcx (by decide) (by decide),bStable .r14 (by decide) (by decide),
      aKeep .rsp (by decide),aKeep .rcx (by decide),aKeep .r15 (by decide)]
    rfl
  change SelectionBody s (step (storeQ (indexed .r12) .rax 4) f)
  rw [store_indexed _ _ _ _ fLive]
  refine ⟨?_,fStable,fLive,?_⟩
  · rw [show f.mem = s.mem from fMem.trans (eMem.trans (dMem.trans (bMem.trans aMem))),value]
    unfold atWord
    rw [fStable .r12 (by decide) (by decide),fStable .rcx (by decide) (by decide)]
  · change f.rip+4#64 = _
    rw [show f.rip = _ from fPC,show e.rip = _ from ePC,show d.rip = _ from dPC,show b.rip = _ from bPC,aPC]
    simp only [BitVec.add_assoc]
    rfl

end Crypto.BlsG2Add.X86_64
