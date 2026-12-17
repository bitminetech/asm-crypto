import Proofs.KzgComputeKzgProof.X86Initial
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5600000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move execute_append move_effect)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister saveEvents rangeEvents run_save_registers)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted pushInstruction call_push_step)
open Crypto.Kzg.FrInverse.X86_64 (inverseFrame framed frame_effect framed_pc framed_stack )
open Crypto.X86_64 (DataByte Event)
open Crypto.Kzg.FrPow.X86_64 (region_data)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.Keccak256 (byteLength)

private theorem push_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    observations (slots.map pushInstruction) s = saveEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons pair remaining ih =>
    obtain ⟨r,n⟩ := pair
    simp only [List.map_cons, observations, rangeEvents]
    rw [call_push_step _ _ live]
    have running : (saveRegister s (r,n)).ms = none := live
    have rest := ih _ running
    simp only [observations] at rest
    rw [rest]
    have sp : (saveRegister s (r,n)).regs.get .rsp = s.regs.get .rsp - 8#64 := Regs.get_set_same s.regs .rsp _
    rw [sp]
    rfl

private def adjust : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩


def enterTrace (base sp work : Val) : List Event :=
  saveEvents base sp saveSlots ++ [(base + 10#64,adjust,[]),
    (base + 14#64,move .rbx .rdi,[]),(base + 17#64,move .rbp .rsi,[]),(base + 20#64,move .r12 .rdx,[]),(base + 23#64,move .r13 .rcx,[]),
    (base + 26#64,move .r14 .r8,[]),(base + 29#64,move .r15 .r9,[]),
    (base + 32#64,⟨.mov .q (.reg .rax) (.imm 0),7⟩,[]),(base + 39#64,scale,[]),
    (base + 43#64,⟨.bin .add .q (.reg .rax) (.imm 2097152),6⟩,[]),
    (base + 49#64,compareSize,[⟨false,work,8⟩]),(base + 53#64,capacityBranch,[])]

theorem enter_trace (s : Cpu) (live : s.ms = none) :
    observations (enterCode ++ [capacityBranch]) s = enterTrace s.rip (s.regs.get .rsp) (s.regs.get .rcx) := by
  have split : inverseFrame = saveSlots.map pushInstruction ++ [adjust] := rfl
  have pushed := run_save_registers saveSlots s live
  change execute (saveSlots.map pushInstruction) s = _ at pushed
  have pushedPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  have active : (framed s).ms = none := live


  have preserved : (framed s).regs.get .rcx = s.regs.get .rcx := by
    simp (config := {decide := true}) [framed,saveSlots,saveRegister,Regs.get_set_ne]
  change observations (inverseFrame ++ (stash ++ [compareSize,capacityBranch])) s = _
  rw [observations_append,frame_effect _ live,split,observations_append,push_events _ _ live,
    pushed,enterTrace,observations_append]
  have adjustTrace : observations [adjust] (saveSlots.foldl saveRegister s) =
      [(s.rip + 10#64,adjust,[])] := by
    change [((saveSlots.foldl saveRegister s).rip,adjust,[])] = _
    rw [pushedPC]
  rw [adjustTrace]
  have stashTrace (u : Cpu) (ok : u.ms = none) :
      observations stash u = [(u.rip,move .rbx .rdi,[]),(u.rip + 3#64,move .rbp .rsi,[]),
        (u.rip + 6#64,move .r12 .rdx,[]),(u.rip + 9#64,move .r13 .rcx,[]),
        (u.rip + 12#64,move .r14 .r8,[]),(u.rip + 15#64,move .r15 .r9,[]),
    (u.rip + 18#64,⟨.mov .q (.reg .rax) (.imm 0),7⟩,[]),(u.rip + 25#64,scale,[]),
        (u.rip + 29#64,⟨.bin .add .q (.reg .rax) (.imm 2097152),6⟩,[])] := by
    let moves := [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx,move .r14 .r8,move .r15 .r9]
    let amount : List Instr := [⟨.mov .q (.reg .rax) (.imm 0),7⟩,scale,
      ⟨.bin .add .q (.reg .rax) (.imm 2097152),6⟩]
    have amountTrace (w : Cpu) (liveW : w.ms = none) :
        observations amount w = [(w.rip,⟨.mov .q (.reg .rax) (.imm 0),7⟩,[]),
          (w.rip + 7#64,scale,[]),(w.rip + 11#64,⟨.bin .add .q (.reg .rax) (.imm 2097152),6⟩,[])] := by
      simp only [observations,amount,rangeEvents]
      rw [step_mov_reg_imm _ _ _ liveW,(scaled _ (by exact liveW)).2.1]
      simp only [BitVec.add_assoc]
      rfl
    change observations (moves ++ amount) u = _
    have done : (execute moves u).ms = none ∧ (execute moves u).rip = u.rip + 18#64 := by
      simp only [moves,execute,List.foldl_cons,List.foldl_nil]
      rw [move_effect _ .rbx _ ok,move_effect _ .rbp _ (by exact ok),move_effect _ .r12 _ (by exact ok),
          move_effect _ .r13 _ (by exact ok),move_effect _ .r14 _ (by exact ok),move_effect _ .r15 _ (by exact ok)]
      simp only [BitVec.add_assoc]
      exact ⟨ok,rfl⟩
    rw [observations_append,amountTrace _ done.1,done.2]
    simp only [observations,moves,rangeEvents]
    rw [move_effect _ .rbx _ ok,move_effect _ .rbp _ (by exact ok),move_effect _ .r12 _ (by exact ok),
        move_effect _ .r13 _ (by exact ok),move_effect _ .r14 _ (by exact ok)]
    simp only [BitVec.add_assoc]
    rfl
  rw [stashTrace _ active]
  have tail (u : Cpu) (ok : u.ms = none) :
      observations [compareSize,capacityBranch] u =
        [(u.rip,compareSize,[⟨false,u.regs.get .r13,8⟩]),(u.rip + 4#64,capacityBranch,[])] := by
    simp only [observations,rangeEvents,compare_size _ ok]
    simp [Crypto.HMACSHA256.X86_64.localAccesses,compareSize,capacityBranch,Ea.addr,Ea.offset,
      Cpu.getReg,Size.bytes,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]
    all_goals rfl
  obtain ⟨regs,pc,_,ok⟩ := stash_effect (framed s) active
  rw [tail _ ok,regs,pc,framed_pc]
  simp (config := {decide := true}) [BitVec.add_assoc,Regs.get_set_ne,preserved]

private theorem push_offset (slots : List (GPR × Nat)) (pc sp : Val) {e : Event} {a : DataAccess}
    (seen : e ∈ saveEvents pc sp slots) (belongs : a ∈ e.2.2) :
    ∃ i < slots.length, a = ⟨true, sp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ := by
  induction slots generalizing pc sp with
  | nil => simp [saveEvents] at seen
  | cons item tail ih =>
    obtain ⟨register, len⟩ := item
    rw [saveEvents] at seen
    rcases List.mem_cons.mp seen with rfl | later
    · obtain rfl := List.mem_singleton.mp belongs
      exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, fits, whereAt⟩ := ih _ _ later
      refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [whereAt, BitVec.sub_sub, ← BitVec.ofNat_add,
        show 8 + 8 * (i + 1) = 8 * (i + 1 + 1) by omega]

theorem frame_write {rom : Crypto.Baseline.Region → Prop} {profile : Profile} {base : Val} {s : Cpu} {n : Nat} (c : Invocation rom profile base s n) (off width : Nat)
    (fits : off + width ≤ 1608) :
    DataPermitted c.authority ⟨true, (frame s).base + BitVec.ofNat 64 off, width⟩ :=
  region_data c.authority _ c.mapping.stackValid true (fun p h => c.writable p (.inl h)) _ _ fits

theorem frame_shifted (sp : Val) (off : Nat) (inside : off ≤ 1608) :
    sp - BitVec.ofNat 64 off = sp - 1608#64 + BitVec.ofNat 64 (1608 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 1608 off (by omega) inside]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, ← BitVec.add_assoc (-1608#64), show -1608#64 + 1608#64 = 0#64 by decide +kernel,
    BitVec.zero_add]

theorem Invocation.enter_grants {rom : Crypto.Baseline.Region → Prop} {profile : Profile} {base : Val} {s : Cpu} {n : Nat} (c : Invocation rom profile base s n) {e : Event}
    (seen : e ∈ observations (enterCode ++ [capacityBranch]) s) {a : DataAccess} (member : a ∈ e.2.2) :
    DataPermitted c.authority a := by
  rw [enter_trace s c.live, enterTrace] at seen
  rcases List.mem_append.mp seen with push | other
  · obtain ⟨i, fits, atStack⟩ := push_offset saveSlots _ _ push member
    change i < 6 at fits
    rw [atStack, frame_shifted (s.regs.get .rsp) (8 * (i + 1)) (by omega)]
    exact frame_write c _ 8 (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at other

    rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_singleton,List.not_mem_nil] at member
    subst a
    have perm := region_data c.authority _ c.header_valid false (fun p h =>
      c.readable p (.inr (.inr (.inl (c.mapping.header_inside p h))))) 0 8 (by exact Nat.le_refl 8)
    simpa [buffers,Buffers.header] using perm

theorem Invocation.first {rom : Crypto.Baseline.Region → Prop} {profile : Profile} {base : Val} {s : Cpu} {n : Nat} (c : Invocation rom profile base s n) :
    LinkedReplay (family profile base) c.authority s (observations (enterCode ++ [capacityBranch]) s)
      (execute (enterCode ++ [capacityBranch]) s) :=
  fragment_replay (enter_checked profile) (by simpa using c.pc) c.image.wrapper c.image.rights
    (fun _ e _ h => c.enter_grants e h) c.start.2.2.1

end Crypto.Kzg.ComputeKzgProof.X86_64
