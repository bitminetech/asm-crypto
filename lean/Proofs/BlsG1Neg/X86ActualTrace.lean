import Proofs.BlsG1Neg.X86ActualRights
import Proofs.BlsG1Neg.X86WrapperTrace

namespace Crypto.BlsG1Neg.X86Profiles
open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.BlsG1Neg.X86_64 (observations observations_append copyEventsSeries coordinate_events
  copy_sequence_events address address_effect move copyCoordinate coordinate_copy)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister saveEvents rangeEvents run_save_registers)

private theorem plain_trace (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, localAccesses t i = Crypto.HMACSHA256.X86_64.localAccesses t i) :
    observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]

private theorem pushes_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    rangeEvents (slots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩)) s =
      saveEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨reg, len⟩ := item
    have effect : step ⟨.push .q (.reg reg), len⟩ s = saveRegister s (reg, len) := by
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Size.bytes]
    change (_, _, _) :: rangeEvents _ (step ⟨.push .q (.reg reg), len⟩ s) = _
    rw [effect, ih (saveRegister s (reg, len)) live]
    simp only [saveRegister, saveEvents, Regs.get_set_same]
    rfl

def entryEvents (pc sp : Val) : List Event :=
  saveEvents pc sp saveSlots ++
    [(pc + 10#64, ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩, []),
     (pc + 14#64, move .rbx .rdi, []), (pc + 17#64, move .rbp .rsi, [])]

set_option maxRecDepth 8192 in
theorem entry_events (s : Cpu) (live : s.ms = none) :
    observations entry s = entryEvents s.rip (s.regs.get .rsp) := by
  let pushes : List Instr := saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩)
  have approved : ∀ i ∈ pushes, ∀ t, localAccesses t i = Crypto.HMACSHA256.X86_64.localAccesses t i := by
    intro i member t
    simp only [pushes, saveSlots, List.map, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hp : observations pushes s = saveEvents s.rip (s.regs.get .rsp) saveSlots := by
    rw [plain_trace _ _ approved, pushes_events _ _ live]
  have pushEffect : execute pushes s = pushed s := by
    unfold execute pushed pushes
    exact run_save_registers _ _ live
  have frameLive : (pushed s).ms = none := by change s.ms = none; exact live
  have framePc : (pushed s).rip = s.rip + 10#64 := by
    simp [pushed, saveSlots, saveRegister, BitVec.add_assoc]
  rw [entry, observations_append, hp, pushEffect]
  simp only [observations]
  rw [step_sub_reg_imm _ _ _ frameLive]
  unfold move
  rw [step_mov_reg_reg _ _ _ (by exact frameLive)]
  simp (config := {decide := true}) [entryEvents, framePc, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, move, Cpu.getReg,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView, Value.trunc_q, BitVec.add_assoc]

theorem stage_events (s : Cpu) (live : s.ms = none) :
    observations stagedCopy s =
      [(s.rip, address .rcx .rbx 48 4, []), (s.rip + 4#64, address .rdx .rsp 0 4, [])] ++
        copyEventsSeries (s.rip + 8#64) (s.regs.get .rbx + 48#64) (s.regs.get .rsp) 6 := by
  rw [stagedCopy, observations_append, stage_start_effect _ live]
  change _ ++ observations (Crypto.BlsG1Neg.X86_64.copySequence 6) (stageStart s) = _
  rw [copy_sequence_events _ _ (show (stageStart s).ms = none from live)]
  simp only [observations, address_effect _ .rcx .rbx 48 4 live]
  simp (config := {decide := true}) [stageStart, Regs.get_set_ne, Regs.get_set_same, address,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, BitVec.add_assoc]

theorem args_events (s : Cpu) (live : s.ms = none) :
    observations arguments s =
      [(s.rip, address .rdi .rsp 0 4, []), (s.rip + 4#64, address .rsi .rbp 48 4, [])] := by
  simp only [arguments, observations]
  rw [address_effect _ .rdi .rsp 0 4 live]
  rfl

def prefixEvents (pc sp src dst : Val) : List Event :=
  entryEvents pc sp ++
    [(pc + 20#64, address .rcx .rbx 0 3, []), (pc + 23#64, address .rdx .rbp 0 4, [])] ++
    copyEventsSeries (pc + 27#64) src dst 6 ++
    [(pc + 111#64, address .rcx .rbx 96 4, []), (pc + 115#64, address .rdx .rbp 96 4, [])] ++
    copyEventsSeries (pc + 119#64) (src + 96#64) (dst + 96#64) 6 ++
    [(pc + 203#64, address .rcx .rbx 48 4, []), (pc + 207#64, address .rdx .rsp 0 4, [])] ++
    copyEventsSeries (pc + 211#64) (src + 48#64) (sp - 104#64) 6 ++
    [(pc + 295#64, address .rdi .rsp 0 4, []), (pc + 299#64, address .rsi .rbp 48 4, [])]

set_option maxRecDepth 8192 in
theorem prefix_events (s : Cpu) (live : s.ms = none) :
    observations beforeCall s = prefixEvents s.rip (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi) := by
  have ep := entry_public s
  have active : (entered s).ms = none := ep.2.2.2.2.trans live
  have x := coordinate_copy (entered s) 0 3 active
  have z := coordinate_copy (firstCopy s) 96 4 x.live
  have y := staged_copy (secondCopy s) z.live
  have liveX : (firstCopy s).ms = none := x.live
  have liveZ : (secondCopy s).ms = none := z.live
  have liveY : (staged s).ms = none := y.live
  have pcX : (firstCopy s).rip = s.rip + 111#64 := by change (execute (copyCoordinate 0 3) (entered s)).rip = _; rw [x.pc, ep.2.2.2.1]; simp [BitVec.add_assoc]
  have pcZ : (secondCopy s).rip = s.rip + 203#64 := by change (execute (copyCoordinate 96 4) (firstCopy s)).rip = _; rw [z.pc, pcX]; simp [BitVec.add_assoc]
  have pcY : (staged s).rip = s.rip + 295#64 := by change (execute stagedCopy (secondCopy s)).rip = _; rw [y.pc, pcZ]; simp [BitVec.add_assoc]
  have srcX : (firstCopy s).regs.get .rbx = s.regs.get .rdi := (x.kept .rbx (by decide) (by decide) (by decide)).trans ep.1
  have dstX : (firstCopy s).regs.get .rbp = s.regs.get .rsi := (x.kept .rbp (by decide) (by decide) (by decide)).trans ep.2.1
  have srcZ : (secondCopy s).regs.get .rbx = s.regs.get .rdi := (z.kept .rbx (by decide) (by decide) (by decide)).trans srcX
  have spX : (firstCopy s).regs.get .rsp = s.regs.get .rsp - 104#64 := (x.kept .rsp (by decide) (by decide) (by decide)).trans ep.2.2.1
  have spZ : (secondCopy s).regs.get .rsp = s.regs.get .rsp - 104#64 := (z.kept .rsp (by decide) (by decide) (by decide)).trans spX
  unfold beforeCall
  simp only [observations_append, execute_append, entry_effect s live]
  change observations entry s ++ observations (copyCoordinate 0 3) (entered s) ++
    observations (copyCoordinate 96 4) (firstCopy s) ++ observations stagedCopy (secondCopy s) ++
    observations arguments (staged s) = _
  rw [entry_events _ live, coordinate_events _ _ _ active, coordinate_events _ _ _ liveX,
    stage_events _ liveZ, args_events _ liveY, ep.1, ep.2.1, ep.2.2.2.1,
    srcX, dstX, pcX, srcZ, spZ, pcZ, pcY]
  have zero (v : Val) : v + 0 = v := BitVec.add_zero v
  simp only [prefixEvents, zero, List.append_assoc, BitVec.add_assoc]
  rfl

private theorem pop_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (fixed : ∀ item ∈ slots, item.1 ≠ .rsp) :
    rangeEvents (slots.map Crypto.HMACSHA256.X86_64.popInstruction ++ [⟨.ret, 1⟩]) s =
      Crypto.HMACSHA256.X86_64.restoreEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    have kept := fixed item List.mem_cons_self
    have following := ih (Crypto.HMACSHA256.X86_64.restoreSlot s item) live
      (fun p h => fixed p (List.mem_cons_of_mem _ h))
    change (_, _, _) :: rangeEvents (rest.map _ ++ [⟨.ret, 1⟩])
      (step (Crypto.HMACSHA256.X86_64.popInstruction item) s) = _
    rw [Crypto.HMACSHA256.X86_64.pop_step _ _ live, following]
    simp only [Crypto.HMACSHA256.X86_64.restoreSlot, Regs.get_set_ne _ _ _ _ kept, Regs.get_set_same]
    rfl

def exitEvents (pc sp : Val) : List Event :=
  (pc, ⟨.mov .d (.reg .rax) (.imm 0), 5⟩, []) ::
  (pc + 5#64, ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩, []) ::
    Crypto.HMACSHA256.X86_64.restoreEvents (pc + 9#64) (sp + 56#64) Crypto.HMACSHA256.X86_64.returnSlots

set_option maxRecDepth 8192 in
theorem exit_events (s : Cpu) (live : s.ms = none) : observations afterCall s = exitEvents s.rip (s.regs.get .rsp) := by
  change _ :: observations (Crypto.HMACSHA256.X86_64.returnCode 56#64 4)
    (step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s) = _
  have agrees : ∀ i ∈ Crypto.HMACSHA256.X86_64.returnCode 56#64 4, ∀ t,
      localAccesses t i = Crypto.HMACSHA256.X86_64.localAccesses t i := by
    intro i found t
    simp only [Crypto.HMACSHA256.X86_64.returnCode, Crypto.HMACSHA256.X86_64.returnSlots, List.map,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [Crypto.BlsG1Neg.X86_64.status_effect _ live, plain_trace _ _ agrees]
  let t := Crypto.BlsG1Neg.X86_64.clearStatus s
  have fixed : ∀ item ∈ Crypto.HMACSHA256.X86_64.returnSlots, item.1 ≠ .rsp := by
    intro item member
    simp only [Crypto.HMACSHA256.X86_64.returnSlots, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have rest := pop_events _ (Crypto.HMACSHA256.X86_64.releaseFrame t 56 4) (by exact live) fixed
  change _ :: _ :: rangeEvents (Crypto.HMACSHA256.X86_64.returnSlots.map _ ++ [⟨.ret, 1⟩])
    (step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ t) = _
  rw [Crypto.HMACSHA256.X86_64.release_step _ _ _ (by exact live), rest]
  simp (config := {decide := true}) [exitEvents, t, Crypto.BlsG1Neg.X86_64.clearStatus,
    Crypto.HMACSHA256.X86_64.releaseFrame, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

#print axioms exit_events
#print axioms prefix_events
#print axioms entry_events
end Crypto.BlsG1Neg.X86Profiles
