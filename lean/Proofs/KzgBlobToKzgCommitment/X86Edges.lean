import Proofs.KzgBlobToKzgCommitment.X86Start
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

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
    bv_decide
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

def parseTrace (base sp : Val) : Trace := [(base + 53#64,(⟨.lea .q .r14 {base := some .r12,disp := 8}, 5⟩),[]),(base + 58#64,Crypto.Poly1305.X86_64.move .rdx .r14,[]),(base + 61#64,Crypto.Poly1305.X86_64.move .rdi .rbp,[]),(base + 64#64,inputPointer .rsi x86CountDelta 64,[]),(base + 71#64,parseCall,[⟨true,sp - 8#64,8⟩])]

theorem parse_trace (pc : u.rip = base + 53#64) (live : u.ms = none) :
    observations (prepareParse ++ [parseCall]) u = parseTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_parse_effect base u pc live]
  have site : (parseReady base u).rip = base + 71#64 := by
    change u.rip + 18#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [parseCall] (parseReady base u) =
      [(base + 71#64,parseCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((parseReady base u).rip,parseCall,[DataAccess.mk true ((parseReady base u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [parseReady,Regs.get_set_ne]
  rw [after,prepareParse,parseTrace]
  change [(u.rip,(⟨.lea .q .r14 {base := some .r12,disp := 8}, 5⟩ : Instr),([] : List DataAccess)),((step (⟨.lea .q .r14 {base := some .r12,disp := 8}, 5⟩) u).rip,Crypto.Poly1305.X86_64.move .rdx .r14,([] : List DataAccess)),((step (Crypto.Poly1305.X86_64.move .rdx .r14) (step (⟨.lea .q .r14 {base := some .r12,disp := 8}, 5⟩) u)).rip,Crypto.Poly1305.X86_64.move .rdi .rbp,([] : List DataAccess)),((step (Crypto.Poly1305.X86_64.move .rdi .rbp) (step (Crypto.Poly1305.X86_64.move .rdx .r14) (step (⟨.lea .q .r14 {base := some .r12,disp := 8}, 5⟩) u))).rip,inputPointer .rsi x86CountDelta 64,([] : List DataAccess))] ++ _ = _
  rw [step_lea _ _ _ (by exact live) rfl]
  rw [move_effect _ .rdx .r14 (by exact live),move_effect _ .rdi .rbp (by exact live)]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem parse_path (h : Intact c u) (pc : u.rip = base + 53#64) (live : u.ms = none)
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

def statusTrace (base : Val) : Trace := [(base + 76#64,testStatus,[]),(base + 78#64,statusBranch,[])]

theorem status_trace (pc : u.rip = base + 76#64) (live : u.ms = none) :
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

theorem status_path (h : Intact c u) (pc : u.rip = base + 76#64) (live : u.ms = none)
    (endLive : (checked u).ms = none) :
    LinkedReplay (family profile base) c.authority u (statusTrace base) (checked u) := by
  rw [← status_trace pc live]
  refine fragment_replay (status_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [status_trace pc live,statusTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl <;> cases member

#print axioms status_path

end Crypto.Kzg.BlobToKzgCommitment.X86_64
