import Proofs.KzgRecoverCellsAndKzgProofs.X86SpectralEffect

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 17000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
open Transforms (Step)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)

theorem setup (c : Context) (b : Step) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep b s t ∧ t.mem = s.mem ∧ t.rip = c.base + BitVec.ofNat 64 (call c.adx b).1 ∧
    t.regs.get .rdi = values b s ∧
    t.regs.get .rsi = order c ∧
    t.regs.get .rdx = table b s ∧
    t.regs.get .rcx = direction c b := by
  cases b
  · have h := effect0 s live 1048576 (if c.adx then 11941 else 12053) (-16601#64)
    rw [pc] at h
    cases e : c.adx <;> simp only [args,code,offset,e,order,BitVec.add_assoc] at h ⊢ <;> exact h
  · have h := effect1 s live 262144 (if c.adx then 11801 else 11913) (-16736#64)
    rw [pc] at h
    cases e : c.adx <;> simp only [args,code,offset,e,order,BitVec.add_assoc] at h ⊢ <;> exact h
  · have h := effect2 s live 262144 (if c.adx then 11765 else 11877) (-16773#64)
    rw [pc] at h
    cases e : c.adx <;> simp only [args,code,offset,e,order,BitVec.add_assoc] at h ⊢ <;> exact h
  · have h := effect2 s live 1048576 (if c.adx then 11715 else 11827) (-16823#64)
    rw [pc] at h
    cases e : c.adx <;> simp only [args,code,offset,e,order,BitVec.add_assoc] at h ⊢ <;> exact h
  · have h := effect2 s live 262144 (if c.adx then 11553 else 11665) (-16977#64)
    rw [pc] at h
    cases e : c.adx <;> simp only [args,code,offset,e,order,BitVec.add_assoc] at h ⊢ <;> exact h

theorem same_log (c : Context) (b : Step) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) :
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx b) s = Crypto.Kzg.CellChallenge.X86_64.eventsFor (code c.adx b) t := by
  cases b <;> simp only [code,fromReg,eventsFor]
  all_goals simp (disch := first | exact ls | exact lt | rfl) only [step_mov_reg_reg,step_lea]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,pc]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
