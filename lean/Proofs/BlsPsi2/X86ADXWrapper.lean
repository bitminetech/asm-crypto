import Proofs.BlsPsi2.X86ADXCode
import Proofs.X25519Invert.X86Platform
import Proofs.X86_64.LinkedExecution

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ObservedByte ReadsAgree platformState)
open Crypto.X86_64.Linked (Family)
open Crypto.Poly1305.X86_64 (localAccesses localAccesses_overlay)

def setFinite : Instr := ⟨.setcc .ne (.reg .r12),4⟩
def negateMask : Instr := ⟨.un .neg .q (.reg .r12),3⟩

def observes (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  if i = setFinite ∨ i = negateMask then some [] else localAccesses s i

inductive WrapperForm : Instr → Prop where
  | ordinary {op} : Crypto.X25519.Invert.X86_64.LinkedForm op →
      op ≠ setFinite → op ≠ negateMask → WrapperForm op
  | setMask : WrapperForm setFinite
  | negate : WrapperForm negateMask

private theorem overlay (s : Cpu) (m : Mem) (op : Instr) :
    observes {s with mem := m} op = observes s op := by
  unfold observes
  split
  · rfl
  · exact localAccesses_overlay _ _ _

private theorem effects {i : Instr} (form : WrapperForm i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (seen : observes s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ e : MemoryEffect, (∀ p, e.touches p → ObservedByte data true p) ∧
      (step i s).mem = e.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := e.apply m} := by
  cases form with
  | ordinary shape nS nN =>
    have access : localAccesses s i = some data := by simpa [observes,nS,nN] using seen
    exact shape.memory_effect s m data live access reads
  | setMask =>
    rw [setFinite,step_setcc_reg .ne .r12 live,step_setcc_reg .ne .r12 (by exact live)]
    exact ⟨.none,fun _ h => h.elim,rfl,rfl⟩
  | negate =>
    refine ⟨.none,fun _ h => h.elim,?_,?_⟩ <;>
      simp [negateMask,step_neg_reg,Live,live,Operand.locked,Cpu.readOperand,Cpu.getReg,
        Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,MemoryEffect.apply]

private theorem platform {i : Instr} (form : WrapperForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | ordinary known _ _ => exact Crypto.X25519.Invert.X86_64.linked_platform known s live
  | setMask => rw [setFinite,step_setcc_reg .ne .r12 live]; rfl
  | negate =>
    simp [negateMask,step_neg_reg,Live,live,Operand.locked,Cpu.readOperand,Cpu.getReg,
      Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,platformState,Flags.neg,Flags.fromResult]

def wrapper (base : Val) : Family Unit where
  bytes := fun _ => x86ShaInstructions
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun _ => WrapperForm
  observes := fun _ => observes
  observes_overlay := fun _ => overlay
  memory_effect := effects
  platform := platform

end Crypto.BlsPsi2.X86_64.ADX
