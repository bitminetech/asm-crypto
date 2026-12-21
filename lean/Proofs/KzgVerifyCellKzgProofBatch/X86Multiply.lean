import Proofs.KzgVerifyCellKzgProofBatch.X86Chain

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Native

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ReadsAgree platformState linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (observes observes_overlay supported)

def multiply : Instr := ⟨.imulr .q .rsi (.mem (fromReg .rsp 88#64)) (some 144),9⟩
def slot (s : Cpu) := s.regs.get .rsp + 88#64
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
  have value : ({s with mem := other} : Cpu).readOperand .q (s.rip + 9#64)
        (.mem (fromReg .rsp 88#64)) =
      s.readOperand .q (s.rip + 9#64) (.mem (fromReg .rsp 88#64)) := by
    simpa [Cpu.readOperand,Cpu.readMem,fromReg,Ea.addr,Ea.offset,slot,BitVec.add_comm] using eq
  simp only [BitVec.ofNat_eq_ofNat]
  rw [value]

/-- Both instruction forms fetch from the same bytes with the same decoder. -/
def family (bytes : List (Array UInt8)) (base : Val) : Family Bool where
  bytes := fun _ => bytes
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun extra i => if extra then i = multiply else Block.Kind i
  observes := fun extra s i => if extra then some (operand s) else observes s i
  observes_overlay := by
    intro extra s m i
    cases extra
    · exact observes_overlay s m i
    · rfl
  memory_effect := by
    intro extra i form s other data live obs reads
    cases extra
    · exact (Block.family bytes base).memory_effect (r := ()) form s other data live obs reads
    · change i = multiply at form
      subst i
      have equal : operand s = data := Option.some.inj obs
      subst data
      exact ⟨.none,fun _ h => h.elim,multiply_memory s other live reads⟩
  platform := by
    intro extra i form s live
    cases extra
    · exact (Block.family bytes base).platform (r := ()) form s live
    · change i = multiply at form
      subst i
      rw [multiply,step_imulr _ _ _ _ live rfl rfl]
      rfl

variable {bytes : List (Array UInt8)} {base : Val} {auth : Authority}
  {s t : Cpu} {log : List Event}

theorem lift (path : LinkedReplay (Block.family bytes base) auth s log t) :
    LinkedReplay (family bytes base) auth s log t := by
  induction path with
  | nil => exact .nil _
  | step live fetch kind seen rights _ ih =>
    exact .step (family := family bytes base) (r := false) live fetch kind seen rights ih

#print axioms multiply_memory
#print axioms lift
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Native
