import Proofs.KzgVerifyCellKzgProofBatch.X86SearchOps

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Spill

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ReadsAgree platformState linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Blocks (Context Installed)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.ChaCha20.X86_64 (fromReg)

def multiply : Instr := ⟨.imulr .q .rdi (.mem (fromReg .rsp 104#64)) (some 48),6⟩
def slot (s : Cpu) := s.regs.get .rsp + 104#64
def operand (s : Cpu) : List DataAccess := [⟨false,slot s,8⟩]

theorem multiply_memory (s : Cpu) (other : Mem) (live : s.ms = none)
    (reads : ReadsAgree (operand s) s.mem other) :
    (X86.step multiply s).mem = s.mem ∧
    X86.step multiply {s with mem := other} = {X86.step multiply s with mem := other} := by
  have eq : other.readSize .q (slot s) = s.mem.readSize .q (slot s) :=
    Mem.readN_congr _ _ _ _ (fun j hj =>
      reads _ ⟨⟨false,slot s,8⟩,List.mem_cons_self,rfl,j,hj,rfl⟩)
  rw [multiply,step_imulr _ _ _ _ live rfl rfl,step_imulr _ _ _ _ (by exact live) rfl rfl]
  refine ⟨rfl,?_⟩
  have value : ({s with mem := other} : Cpu).readOperand .q (s.rip + 6#64)
        (.mem (fromReg .rsp 104#64)) =
      s.readOperand .q (s.rip + 6#64) (.mem (fromReg .rsp 104#64)) := by
    simpa [Cpu.readOperand,Cpu.readMem,fromReg,Ea.addr,Ea.offset,slot,BitVec.add_comm] using eq
  simp only [BitVec.ofNat_eq_ofNat]
  rw [value]

def family (bytes : List (Array UInt8)) (base : Val) : Family (Option Bool) where
  bytes := fun _ => bytes
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun r i => match r with
    | none => i = multiply
    | some k => (Native.family bytes base).form k i
  observes := fun r s i => match r with
    | none => some (operand s)
    | some k => (Native.family bytes base).observes k s i
  observes_overlay := by
    intro r s m i
    cases r with
    | none => rfl
    | some k => exact (Native.family bytes base).observes_overlay k s m i
  memory_effect := by
    intro r i form s other data live obs reads
    cases r with
    | some k => exact (Native.family bytes base).memory_effect (r := k) form s other data live obs reads
    | none =>
      change i = multiply at form
      subst i
      have equal : operand s = data := Option.some.inj obs
      subst data
      exact ⟨.none,fun _ h => h.elim,multiply_memory s other live reads⟩
  platform := by
    intro r i form s live
    cases r with
    | some k => exact (Native.family bytes base).platform (r := k) form s live
    | none =>
      change i = multiply at form
      subst i
      rw [multiply,step_imulr _ _ _ _ live rfl rfl]
      rfl

abbrev Path (c : Context) :=
  LinkedReplay (family (Calls.bytes c.adx .verify) c.base) c.auth

variable {c : Context} {s t : Cpu} {log : List Event}

theorem lift (path : Search.Path c s log t) : Path c s log t := by
  induction path with
  | nil => exact .nil _
  | @step s t r i rest data live fetch kind seen rights _ ih =>
    exact .step (family := family (Calls.bytes c.adx .verify) c.base) (r := some r)
      live fetch kind seen rights ih

theorem linked (adx : Bool) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (Calls.bytes adx .verify) 350 = some multiply := by
  cases adx <;> decide +kernel

theorem replay (pc : s.rip = c.base + 350#64) (image : Installed c s)
    (live : s.ms = none) (grant : PermittedAccesses c.auth s multiply (operand s)) :
    Path c s [(s.rip,multiply,operand s)] (X86.step multiply s) :=
  .step (family := family (Calls.bytes c.adx .verify) c.base) (r := none)
    live (fetch_loaded image (off := 350) pc (by decide) (linked c.adx)) rfl rfl grant (.nil _)

theorem effect (live : s.ms = none) :
    let u := X86.step multiply s
    u.rip = s.rip + 6#64 ∧ u.ms = none ∧ u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧ u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .rdi = s.mem.readSize .q (slot s) * 48#64 := by
  rw [multiply,step_imulr _ _ _ _ live rfl rfl]
  simp (config := {decide := true}) [live,Cpu.readOperand,Cpu.readMem,fromReg,Ea.addr,Ea.offset,
    Value.trunc_q,Value.writeView_q,Crypto.Kzg.FrMul.X86_64.imul_low,slot,Regs.get_set_ne]

#print axioms effect
#print axioms multiply_memory
#print axioms lift
#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Spill
