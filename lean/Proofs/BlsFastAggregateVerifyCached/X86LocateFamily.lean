import Proofs.BlsFastAggregateVerifyCached.X86Hints

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ReadsAgree MemoryEffect ObservedByte platformState)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsXmd.X86_64 (addRR addRM rd)
open Crypto.ChaCha20.X86_64 (fromReg)

theorem mov_effect (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg r),3⟩ s =
      {s with regs := s.regs.set d (s.regs.get r),rip := s.rip + 3#64} := by
  simp [step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,
    Cpu.setRip,Cpu.writeOperand,Cpu.setReg,Value.writeView_q]

inductive LocateForm : Instr → Prop where
  | move (d r : GPR) : LocateForm ⟨.mov .q (.reg d) (.reg r),3⟩
  | stride (d : GPR) : LocateForm (mulStride d)
  | plus (d r : GPR) : LocateForm ⟨.bin .add .q (.reg d) (.reg r),3⟩
  | slot (d r : GPR) : LocateForm (mulSlot d r)
  | offset (d : GPR) : LocateForm ⟨.bin .add .q (.reg d) (.mem (fromReg .r12 16)),5⟩
  | fetch (off : Val) (n : Nat) : LocateForm (hint off n)

def locateData (s : Cpu) (i : Instr) : List DataAccess :=
  match i.op with
  | .imulr _ _ (.mem _) _ => [rd (s.regs.get .r12+8)]
  | .bin _ _ _ (.mem _) => [rd (s.regs.get .r12+16)]
  | .prefetch _ ea => [⟨false,s.regs.get .rdx+ea.disp,1⟩]
  | _ => []

theorem LocateForm.frame {i : Instr} (form : LocateForm i) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ (step i s).rip = s.rip + BitVec.ofNat 64 i.len ∧
    (step i s).mem = s.mem ∧ platformState (step i s) = platformState s := by
  cases form with
  | move d r => rw [mov_effect _ _ _ live];exact ⟨live,rfl,rfl,rfl⟩
  | stride d => rw [stride_effect _ _ live];exact ⟨live,rfl,rfl,rfl⟩
  | plus d r => rw [addRR _ _ _ _ live];exact ⟨live,rfl,rfl,rfl⟩
  | slot d r => rw [slot_effect _ _ _ live];exact ⟨live,rfl,rfl,rfl⟩
  | offset d => rw [fromReg,addRM _ _ _ _ _ live];exact ⟨live,rfl,rfl,rfl⟩
  | fetch off n => rw [hint_effect _ _ _ live];exact ⟨live,rfl,rfl,rfl⟩

private theorem read_same {s : Cpu} {m : Mem} {address : Val}
    (agree : ReadsAgree [rd address] s.mem m) :
    m.readSize .q address = s.mem.readSize .q address := by
  exact Mem.readN_congr _ _ _ _ fun i hi =>
    agree _ ⟨_, List.mem_singleton.mpr rfl, rfl, i, hi, rfl⟩

theorem LocateForm.overlay {i : Instr} (form : LocateForm i) (s : Cpu) (m : Mem)
    (live : s.ms = none) (agree : ReadsAgree (locateData s i) s.mem m) :
    step i {s with mem := m} = {step i s with mem := m} := by
  cases form with
  | move d r => rw [mov_effect {s with mem := m} _ _ live,mov_effect s _ _ live]
  | plus d r => rw [addRR {s with mem := m} _ _ _ live,addRR s _ _ _ live]
  | slot d r => rw [slot_effect {s with mem := m} _ _ live,slot_effect s _ _ live];rfl
  | fetch off n => rw [hint_effect {s with mem := m} _ _ live,hint_effect s _ _ live]
  | stride d =>
    rw [stride_effect {s with mem := m} _ live,stride_effect s _ live]
    simp only [read_same (s := s) (m := m) (address := s.regs.get .r12 + 8) agree]
    rfl
  | offset d =>
    rw [fromReg,addRM {s with mem := m} _ _ _ _ live,addRM s _ _ _ _ live]
    simp only [read_same (s := s) (m := m) (address := s.regs.get .r12 + 16) agree]

def locateFamily (fast : Bool) (base : Val) : Family Unit where
  bytes := fun _ => bytes fast
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun _ => LocateForm
  observes := fun _ s i => some (locateData s i)
  observes_overlay _ s m i := rfl
  memory_effect := by
    intro _ i form s m data live seen agree
    obtain rfl := Option.some.inj seen
    exact ⟨.none,fun _ h => h.elim,(form.frame s live).2.2.1,form.overlay s m live agree⟩
  platform := fun form s live => (form.frame s live).2.2.2

#print axioms mov_effect
#print axioms LocateForm.frame
#print axioms LocateForm.overlay

end Crypto.BlsFastAggregateVerifyCached.X86_64
