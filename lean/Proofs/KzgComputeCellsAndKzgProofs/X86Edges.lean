import Proofs.KzgComputeCellsAndKzgProofs.X86Start
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Kzg.FrPow.X86_64 (region_data)
variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat} {c : Invocation rom profile base s size}

theorem Intact.loaded (h : Intact c u) : Crypto.X86_64.FieldReplay.loaded profile.bytes base u := by
  intro i hi
  have listed : Fixed rom profile base s (codeRegion profile base) := .inl rfl
  have eq := h.fixed _ listed _ (caller_region_contains_offset _ (c.mapping.constantsValid _ listed) i hi)
  exact (congrArg UInt8.ofBitVec eq).trans (c.image.wrapper i hi)

theorem Invocation.push_grant (c : Invocation rom profile base s size) :
    DataPermitted c.authority ⟨true,s.regs.get .rsp - 56#64 - 8#64,8⟩ := by
  have addr : s.regs.get .rsp - 56#64 - 8#64 = (localFrame s).base + BitVec.ofNat 64 0 := by
    change s.regs.get .rsp - 56#64 - 8#64 = s.regs.get .rsp - 64#64 + 0#64
    rw [BitVec.sub_sub, BitVec.add_zero]; rfl
  rw [addr]
  exact region_data c.authority _ c.local_valid true
    (fun p hit => c.writable p (.inl (c.local_inside p hit))) 0 8 (by change 0 + 8 ≤ 64;decide)

theorem Invocation.fixed_target (c : Invocation rom profile base s size) (r : Region)
    (listed : Fixed rom profile base s r) (pos : 0 < r.bytes) : canonical r.base = true := by
  have hit := caller_region_contains_offset _ (c.mapping.constantsValid r listed) 0 pos
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at hit
  exact (c.readable r.base (.inl (.inr (.inr ⟨r,listed,hit⟩)))).1

theorem Invocation.parse_target (c : Invocation rom profile base s size) : canonical (parseBase base) = true :=
  c.fixed_target (Crypto.Kzg.BlobToPoly.X86_64.codeArea (parseBase base)) (.inr (.inl List.mem_cons_self)) (by unfold Crypto.Kzg.BlobToPoly.X86_64.codeArea;dsimp only;cases profile <;> decide +kernel)

def parseTrace (base sp : Val) : Trace := [(base + 52#64,⟨.lea .q .r15 {base := some .r12,disp := 8}, 5⟩,[]),(base + 57#64,Crypto.Poly1305.X86_64.move .rdx .r15,[]),(base + 60#64,Crypto.Poly1305.X86_64.move .rdi .rbp,[]),(base + 63#64,inputPointer .rsi x86CountDelta 63,[]),(base + 70#64,parseCall,[⟨true,sp - 8#64,8⟩])]

theorem parse_trace (pc : u.rip = base + 52#64) (live : u.ms = none) :
    observations (prepareParse ++ [parseCall]) u = parseTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_parse_effect base u pc live]
  have site : (parseReady base u).rip = base + 70#64 := by
    change u.rip + 18#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [parseCall] (parseReady base u) =
      [(base + 70#64,parseCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((parseReady base u).rip,parseCall,[DataAccess.mk true ((parseReady base u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [parseReady,Regs.get_set_ne]
  rw [after,prepareParse,parseTrace]
  change [(u.rip,(⟨.lea .q .r15 {base := some .r12,disp := 8}, 5⟩ : Instr),([] : List DataAccess)),((step (⟨.lea .q .r15 {base := some .r12,disp := 8}, 5⟩) u).rip,(Crypto.Poly1305.X86_64.move .rdx .r15 : Instr),([] : List DataAccess)),((step (Crypto.Poly1305.X86_64.move .rdx .r15) (step (⟨.lea .q .r15 {base := some .r12,disp := 8}, 5⟩) u)).rip,(Crypto.Poly1305.X86_64.move .rdi .rbp : Instr),([] : List DataAccess)),((step (Crypto.Poly1305.X86_64.move .rdi .rbp) (step (Crypto.Poly1305.X86_64.move .rdx .r15) (step (⟨.lea .q .r15 {base := some .r12,disp := 8}, 5⟩) u))).rip,(inputPointer .rsi x86CountDelta 63 : Instr),([] : List DataAccess))] ++ _ = _
  rw [step_lea _ _ _ (by exact live) rfl]
  rw [move_effect _ .rdx .r15 (by exact live)]
  rw [move_effect _ .rdi .rbp (by exact live)]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem parse_path (h : Intact c u) (pc : u.rip = base + 52#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (endLive : (execute (prepareParse ++ [parseCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (parseTrace base (u.regs.get .rsp))
      (execute (prepareParse ++ [parseCall]) u) := by
  rw [← parse_trace pc live]
  refine fragment_replay (parse_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [parse_trace pc live,parseTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

theorem Invocation.coeff_target (c : Invocation rom profile base s size) : canonical (coeffBase base) = true :=
  c.fixed_target (Crypto.Kzg.EvalToCoeff.X86_64.codeRegion profile.coeff (coeffBase base)) (.inr (.inr (.inl List.mem_cons_self))) (by unfold Crypto.Kzg.EvalToCoeff.X86_64.codeRegion;dsimp only;cases profile <;> decide +kernel)

def coeffTrace (base sp : Val) : Trace := [(base + 79#64,Crypto.Poly1305.X86_64.move .rdi .r15,[]),(base + 82#64,⟨.lea .q .rsi {base := some .r15,disp := 131072}, 7⟩,[]),(base + 89#64,coeffCall,[⟨true,sp - 8#64,8⟩])]

theorem coeff_trace (pc : u.rip = base + 79#64) (live : u.ms = none) :
    observations (prepareCoeff ++ [coeffCall]) u = coeffTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_coeff_effect u live]
  have site : (coeffReady u).rip = base + 89#64 := by
    change u.rip + 10#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [coeffCall] (coeffReady u) =
      [(base + 89#64,coeffCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((coeffReady u).rip,coeffCall,[DataAccess.mk true ((coeffReady u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [coeffReady,Regs.get_set_ne]
  rw [after,prepareCoeff,coeffTrace]
  change [(u.rip,(Crypto.Poly1305.X86_64.move .rdi .r15 : Instr),([] : List DataAccess)),((step (Crypto.Poly1305.X86_64.move .rdi .r15) u).rip,(⟨.lea .q .rsi {base := some .r15,disp := 131072}, 7⟩ : Instr),([] : List DataAccess))] ++ _ = _
  rw [move_effect _ .rdi .r15 (by exact live)]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem coeff_path (h : Intact c u) (pc : u.rip = base + 79#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (endLive : (execute (prepareCoeff ++ [coeffCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (coeffTrace base (u.regs.get .rsp))
      (execute (prepareCoeff ++ [coeffCall]) u) := by
  rw [← coeff_trace pc live]
  refine fragment_replay (coeff_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [coeff_trace pc live,coeffTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

def fk20Trace (base sp : Val) : Trace := [(base + 94#64,Crypto.Poly1305.X86_64.move .rdi .rbx,[]),(base + 97#64,Crypto.Poly1305.X86_64.move .rsi .r15,[]),(base + 100#64,⟨.lea .q .rdx {base := some .r15,disp := 262144}, 7⟩,[]),(base + 107#64,Crypto.Poly1305.X86_64.move .rcx .r13,[]),(base + 110#64,Crypto.Poly1305.X86_64.move .r8 .r14,[]),(base + 113#64,fk20Call,[⟨true,sp - 8#64,8⟩])]

theorem fk20_trace (pc : u.rip = base + 94#64) (live : u.ms = none) :
    observations (prepareFk20 ++ [fk20Call]) u = fk20Trace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_fk20_effect u live]
  have site : (fk20Ready u).rip = base + 113#64 := by
    change u.rip + 19#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [fk20Call] (fk20Ready u) =
      [(base + 113#64,fk20Call,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((fk20Ready u).rip,fk20Call,[DataAccess.mk true ((fk20Ready u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [fk20Ready,Regs.get_set_ne]
  rw [after,prepareFk20,fk20Trace]
  change [(u.rip,(Crypto.Poly1305.X86_64.move .rdi .rbx : Instr),([] : List DataAccess)),((step (Crypto.Poly1305.X86_64.move .rdi .rbx) u).rip,(Crypto.Poly1305.X86_64.move .rsi .r15 : Instr),([] : List DataAccess)),((step (Crypto.Poly1305.X86_64.move .rsi .r15) (step (Crypto.Poly1305.X86_64.move .rdi .rbx) u)).rip,(⟨.lea .q .rdx {base := some .r15,disp := 262144}, 7⟩ : Instr),([] : List DataAccess)),((step (⟨.lea .q .rdx {base := some .r15,disp := 262144}, 7⟩) (step (Crypto.Poly1305.X86_64.move .rsi .r15) (step (Crypto.Poly1305.X86_64.move .rdi .rbx) u))).rip,(Crypto.Poly1305.X86_64.move .rcx .r13 : Instr),([] : List DataAccess)),((step (Crypto.Poly1305.X86_64.move .rcx .r13) (step (⟨.lea .q .rdx {base := some .r15,disp := 262144}, 7⟩) (step (Crypto.Poly1305.X86_64.move .rsi .r15) (step (Crypto.Poly1305.X86_64.move .rdi .rbx) u)))).rip,(Crypto.Poly1305.X86_64.move .r8 .r14 : Instr),([] : List DataAccess))] ++ _ = _
  rw [move_effect _ .rdi .rbx (by exact live)]
  rw [move_effect _ .rsi .r15 (by exact live)]
  rw [step_lea _ _ _ (by exact live) rfl]
  rw [move_effect _ .rcx .r13 (by exact live)]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem fk20_path (h : Intact c u) (pc : u.rip = base + 94#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (endLive : (execute (prepareFk20 ++ [fk20Call]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (fk20Trace base (u.regs.get .rsp))
      (execute (prepareFk20 ++ [fk20Call]) u) := by
  rw [← fk20_trace pc live]
  refine fragment_replay (fk20_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [fk20_trace pc live,fk20Trace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

def statusTrace (base : Val) : Trace := [(base + 75#64,testStatus,[]),(base + 77#64,statusBranch,[])]

theorem status_trace (pc : u.rip = base + 75#64) (live : u.ms = none) :
    observations [testStatus,statusBranch] u = statusTrace base := by
  have tested : step testStatus u =
      (u.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (u.regs.get .rax)) u.undefBit.1 u.flags)).setRip
        (u.rip + 2#64) := by
    simp [testStatus,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg]
    all_goals rfl
  change [(u.rip,testStatus,([] : List DataAccess)),((step testStatus u).rip,statusBranch,[])] = _
  rw [tested]
  simp only [Cpu.setRip,pc,BitVec.add_assoc]
  rfl

theorem status_path (h : Intact c u) (pc : u.rip = base + 75#64) (live : u.ms = none)
    (endLive : (checked u).ms = none) :
    LinkedReplay (family profile base) c.authority u (statusTrace base) (checked u) := by
  rw [← status_trace pc live]
  refine fragment_replay (status_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [status_trace pc live,statusTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl <;> cases member

#print axioms fk20_path

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
