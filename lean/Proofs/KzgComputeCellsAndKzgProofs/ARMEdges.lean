import Proofs.KzgComputeCellsAndKzgProofs.ARMStart
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.Baseline (CallAccess)
variable {base : Word} {s u : State} {size : Nat} {c : Invocation rom base s size}

theorem Intact.loaded (h : Intact c u) : (imageAt base .wrapper).CodeLoaded u.mem := by
  apply Crypto.ARM64.Imported.codeLoaded_of_cells c.image.wrapper
  intro i hi
  exact h.shared _ (c.wrapper_fixed i hi)

theorem Invocation.fetch (c : Invocation rom base s size) (off : Nat) (fit : off + 4 ≤ 192) (next sp : Word) :
    CallAccess (scope rom base s size) (observedAccessEvent ⟨base + BitVec.ofNat 64 off,next,sp,sp,[]⟩) := by
  refine ⟨?_,by simp [observedAccessEvent],fun _ h => h.elim,fun _ h => h.elim⟩
  rintro p (⟨i,hi,rfl⟩ | ⟨a,ha,_⟩)
  · change (scope rom base s size).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact .inl (c.wrapper_fixed _ (by change i < 4 at hi;omega))
  · contradiction

def parseTrace (base sp : Word) : Trace :=
  [straightObs (base + 68#64) sp,straightObs (base + 72#64) sp,straightObs (base + 76#64) sp,straightObs (base + 80#64) sp,⟨base + 84#64,parseBase base,sp,sp,[]⟩]

theorem parse_path (h : Intact c u) (pc : u.pc = base + 68#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (parseTrace base u.sp) (runDecoded (prepareParse ++ [parseCall]) u) ∧
    Allowed rom base s size (parseTrace base u.sp) := by
  constructor
  · have effect := prepare_parse_effect u
    have head := straight parse_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (parseReady u).pc = base + BitVec.ofNat 64 84 := by
      change u.pc + 16#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute parseCall (parseReady u) =
        ((parseReady u).writeReg64 .lr (base + 88#64)).setPC (parseBase base) := by
      rw [parseCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump parse_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareParse u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64 + 4#64) u.sp] := rfl
    have final : instructionObservation parseCall (parseReady u) =
        ⟨base + 84#64,parseBase base,u.sp,u.sp,[]⟩ := by
      unfold instructionObservation
      rw [site]
      change InstructionObservation.mk _ (execute parseCall (parseReady u)).pc _ (execute parseCall (parseReady u)).sp _ = _
      rw [edge]
      rfl
    rw [trace,final,pc] at path
    simp only [BitVec.add_assoc] at path
    rw [run_append,effect]
    exact path
  · intro e mem
    simp only [parseTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact c.fetch 68 (by decide) (base + 68#64 + 4#64) u.sp
    · exact c.fetch 72 (by decide) (base + 72#64 + 4#64) u.sp
    · exact c.fetch 76 (by decide) (base + 76#64 + 4#64) u.sp
    · exact c.fetch 80 (by decide) (base + 80#64 + 4#64) u.sp
    · exact c.fetch 84 (by decide) (parseBase base) u.sp

def coeffTrace (base sp : Word) : Trace :=
  [straightObs (base + 92#64) sp,straightObs (base + 96#64) sp,⟨base + 100#64,coeffBase base,sp,sp,[]⟩]

theorem coeff_path (h : Intact c u) (pc : u.pc = base + 92#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (coeffTrace base u.sp) (runDecoded (prepareCoeff ++ [coeffCall]) u) ∧
    Allowed rom base s size (coeffTrace base u.sp) := by
  constructor
  · have effect := prepare_coeff_effect u
    have head := straight coeff_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (coeffReady u).pc = base + BitVec.ofNat 64 100 := by
      change u.pc + 8#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute coeffCall (coeffReady u) =
        ((coeffReady u).writeReg64 .lr (base + 104#64)).setPC (coeffBase base) := by
      rw [coeffCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump coeff_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareCoeff u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp] := rfl
    have final : instructionObservation coeffCall (coeffReady u) =
        ⟨base + 100#64,coeffBase base,u.sp,u.sp,[]⟩ := by
      unfold instructionObservation
      rw [site]
      change InstructionObservation.mk _ (execute coeffCall (coeffReady u)).pc _ (execute coeffCall (coeffReady u)).sp _ = _
      rw [edge]
      rfl
    rw [trace,final,pc] at path
    simp only [BitVec.add_assoc] at path
    rw [run_append,effect]
    exact path
  · intro e mem
    simp only [coeffTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact c.fetch 92 (by decide) (base + 92#64 + 4#64) u.sp
    · exact c.fetch 96 (by decide) (base + 96#64 + 4#64) u.sp
    · exact c.fetch 100 (by decide) (coeffBase base) u.sp

def fk20Trace (base sp : Word) : Trace :=
  [straightObs (base + 104#64) sp,straightObs (base + 108#64) sp,straightObs (base + 112#64) sp,straightObs (base + 116#64) sp,straightObs (base + 120#64) sp,⟨base + 124#64,fk20Base base,sp,sp,[]⟩]

theorem fk20_path (h : Intact c u) (pc : u.pc = base + 104#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (fk20Trace base u.sp) (runDecoded (prepareFk20 ++ [fk20Call]) u) ∧
    Allowed rom base s size (fk20Trace base u.sp) := by
  constructor
  · have effect := prepare_fk20_effect u
    have head := straight fk20_checked pc h.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (fk20Ready u).pc = base + BitVec.ofNat 64 124 := by
      change u.pc + 20#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute fk20Call (fk20Ready u) =
        ((fk20Ready u).writeReg64 .lr (base + 128#64)).setPC (fk20Base base) := by
      rw [fk20Call,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump fk20_decoded (.call _) site (by decide) (head.keeps_code h.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareFk20 u = [straightObs (u.pc) u.sp, straightObs (u.pc + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64 + 4#64) u.sp, straightObs (u.pc + 4#64 + 4#64 + 4#64 + 4#64) u.sp] := rfl
    have final : instructionObservation fk20Call (fk20Ready u) =
        ⟨base + 124#64,fk20Base base,u.sp,u.sp,[]⟩ := by
      unfold instructionObservation
      rw [site]
      change InstructionObservation.mk _ (execute fk20Call (fk20Ready u)).pc _ (execute fk20Call (fk20Ready u)).sp _ = _
      rw [edge]
      rfl
    rw [trace,final,pc] at path
    simp only [BitVec.add_assoc] at path
    rw [run_append,effect]
    exact path
  · intro e mem
    simp only [fk20Trace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c.fetch 104 (by decide) (base + 104#64 + 4#64) u.sp
    · exact c.fetch 108 (by decide) (base + 108#64 + 4#64) u.sp
    · exact c.fetch 112 (by decide) (base + 112#64 + 4#64) u.sp
    · exact c.fetch 116 (by decide) (base + 116#64 + 4#64) u.sp
    · exact c.fetch 120 (by decide) (base + 120#64 + 4#64) u.sp
    · exact c.fetch 124 (by decide) (fk20Base base) u.sp

def statusTrace (base sp status : Word) : Trace :=
  [⟨base + 88#64,base + (if status = 0 then 92#64 else 132#64),sp,sp,[]⟩]

theorem status_path (h : Intact c u) (pc : u.pc = base + 88#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (statusTrace base u.sp (u.readReg64 .x0)) (checked u) ∧
    Allowed rom base s size (statusTrace base u.sp (u.readReg64 .x0)) := by
  have step := jump status_decoded (.localStep (by decide)) pc (by decide) h.loaded live
    (by rw [status_effect];exact live)
  have obs : [instructionObservation statusBranch u] = statusTrace base u.sp (u.readReg64 .x0) := by
    change [InstructionObservation.mk u.pc (checked u).pc u.sp (checked u).sp []] = _
    rw [(check_return pc).1,checked,status_effect]
    rw [pc]
    rfl
  rw [obs] at step
  refine ⟨step,?_⟩
  intro e hit
  obtain rfl := List.mem_singleton.mp hit
  exact c.fetch 88 (by decide) (base + (if u.readReg64 .x0 = 0 then 92#64 else 132#64)) u.sp

#print axioms fk20_path

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
