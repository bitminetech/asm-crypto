import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationJourney
import Proofs.HMACSHA256.X86Repeat

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear

open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)

def repeatByte : Instr := ⟨.repstrop .rep .stos .b,2⟩

def writes (s : Cpu) : List DataAccess :=
  if s.regs.get .rcx = 0#64 then [] else [⟨true,s.regs.get .rdi,1⟩]

theorem empty (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rcx = 0#64) :
    X86.step repeatByte s = {s with rip := s.rip + 2#64} := by
  simp (config := {decide := true}) [repeatByte,X86.step,Cpu.stopped,Cpu.setRip,live,zero]

theorem store (s : Cpu) (live : s.ms = none) (nz : s.regs.get .rcx ≠ 0#64) :
    X86.step repeatByte s = {s with
      regs := (s.regs.set .rdi (s.regs.get .rdi + (if s.flags.df then -1#64 else 1#64))).set
        .rcx (s.regs.get .rcx - 1#64)
      mem := s.mem.writeSize .b (s.regs.get .rdi) (s.regs.get .rax)} := by
  cases df : s.flags.df <;>
    simp (config := {decide := true}) [repeatByte,X86.step,Cpu.stopped,Cpu.setRip,live,nz,
      RepPrefix.terminates,stringIter,df,Size.bytes,Cpu.writeMem,Cpu.setReg,Cpu.getReg,
      Value.writeView,Value.trunc,Size.mask,Mem.writeSize,Mem.writeN,BitVec.sub_eq_add_neg]
  all_goals
    congr 1
    exact BitVec.and_allOnes

def family (image : List (Array UInt8)) (base : Val) : Family (Option Bool) where
  bytes := fun _ => image
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun r i => match r with
    | none => i = repeatByte
    | some j => (Native.family image base).form j i
  observes := fun r s i => match r with
    | none => some (writes s)
    | some j => (Native.family image base).observes j s i
  observes_overlay := by
    intro r s m i
    cases r with
    | none => rfl
    | some j => exact (Native.family image base).observes_overlay j s m i
  memory_effect := by
    intro r i form s other data live seen reads
    cases r with
    | some j => exact (Native.family image base).memory_effect (r := j) form s other data live seen reads
    | none =>
      change i = repeatByte at form
      subst i
      have eq : writes s = data := Option.some.inj seen
      subst data
      by_cases zero : s.regs.get .rcx = 0#64
      · rw [empty s live zero,empty {s with mem := other} live zero]
        exact ⟨.none,fun _ hit => hit.elim,rfl,rfl⟩
      · rw [store s live zero,store {s with mem := other} live zero]
        refine ⟨.write .b (s.regs.get .rdi) (s.regs.get .rax),?_,rfl,rfl⟩
        intro p hit
        rw [writes,if_neg zero]
        exact ⟨⟨true,s.regs.get .rdi,1⟩,List.mem_cons_self,rfl,hit⟩
  platform := by
    intro r i form s live
    cases r with
    | some j => exact (Native.family image base).platform (r := j) form s live
    | none =>
      change i = repeatByte at form
      subst i
      by_cases zero : s.regs.get .rcx = 0#64
      · rw [empty s live zero]; rfl
      · rw [store s live zero]; rfl

abbrev Path (c : Context) :=
  LinkedReplay (family (Calls.bytes c.adx .verify) c.base) c.auth

variable {c : Context} {s t : Cpu} {log : List Event}

theorem lift (path : Combination.Path c s log t) : Path c s log t := by
  induction path with
  | nil => exact .nil _
  | @step _ _ r _ _ _ live fetch kind seen rights _ ih =>
    exact .step (family := family (Calls.bytes c.adx .verify) c.base) (r := some r)
      live fetch kind seen rights ih

theorem linked (adx : Bool) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (Calls.bytes adx .verify) 1009 = some repeatByte := by
  cases adx <;> decide +kernel

theorem replay (pc : s.rip = c.base + 1009#64) (image : Installed c s)
    (live : s.ms = none) (grant : PermittedAccesses c.auth s repeatByte (writes s)) :
    Path c s [(s.rip,repeatByte,writes s)] (X86.step repeatByte s) :=
  .step (family := family (Calls.bytes c.adx .verify) c.base) (r := none)
    live (fetch_loaded image (off := 1009) pc (by decide) (linked c.adx)) rfl rfl grant (.nil _)

#print axioms empty
#print axioms store
#print axioms lift
#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
