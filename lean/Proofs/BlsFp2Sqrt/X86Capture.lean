import Proofs.BlsFp2Sqrt.X86ScalarPair

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers PermittedAccesses)
open Crypto.Poly1305.X86_64 (execute_append callerEnter)
open Crypto.BlsFp2Neg.X86_64 (move)

set_option maxRecDepth 18000

def pushReg (slot : GPR × Nat) : Instr := ⟨.push .q (.reg slot.1), slot.2⟩

def pushTrace (pc sp : Val) : List (GPR × Nat) → List Event
  | [] => []
  | slot :: tail => (pc, pushReg slot, [⟨true, sp-8#64, 8⟩]) ::
      pushTrace (pc+BitVec.ofNat 64 slot.2) (sp-8#64) tail

private theorem push_semantics (s : Cpu) (slot : GPR × Nat) (live : s.ms = none) :
    step (pushReg slot) s = saveRegister s slot := by
  change step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
  rw [step_push_reg _ _ live]
  simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]

private theorem push_packet {base : Val} (c : Invocation base) (slots : List (GPR × Nat)) (s : Cpu) (off : Nat)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 off)
    (span : off + (slots.map Prod.snd).sum ≤ byteLength instructionBytes)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i+8) + BitVec.ofNat 64 j
      canonical p = true ∧ c.authority.writable p) :
    AllowedPacket base c.authority off (slots.map pushReg) s (pushTrace s.rip (s.regs.get .rsp) slots)
      (slots.foldl saveRegister s) := by
  induction slots generalizing s off with
  | nil => exact ⟨rfl, rfl⟩
  | cons slot tail ih =>
    have effect := push_semantics s slot live
    have nextPC : (saveRegister s slot).rip = base + BitVec.ofNat 64 (off+slot.2) := by
      change s.rip+BitVec.ofNat 64 slot.2 = _
      rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
    have endAt : off+slot.2+(tail.map Prod.snd).sum ≤ byteLength instructionBytes := by
      simp only [List.map_cons, List.sum_cons] at span
      omega
    have fits : off+slot.2 ≤ byteLength instructionBytes := by omega
    let data : List DataAccess := [⟨true, s.regs.get .rsp-8#64, 8⟩]
    let rest := pushTrace (s.rip+BitVec.ofNat 64 slot.2) (s.regs.get .rsp-8#64) tail
    refine ⟨data, rest, pc, live, rfl, ⟨fetch_rights c pc fits, ?_⟩, rfl, ?_⟩
    · intro access hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, hj, rfl⟩ := inside
      exact safe 0 (by simp) j hj rfl
    · rw [effect]
      change AllowedPacket base c.authority (off+slot.2) (tail.map pushReg) (saveRegister s slot)
        (pushTrace (saveRegister s slot).rip ((saveRegister s slot).regs.get .rsp) tail) (tail.foldl saveRegister (saveRegister s slot))
      apply ih (saveRegister s slot) _ live nextPC endAt
      intro i hi j hj aligned
      have next := safe (i+8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister, Regs.get_set_same, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] using next

private theorem capture_safe {base : Val} (c : Invocation base) :
    ∀ i < 8 * saveSlots.length, ∀ j < 8, i % 8 = 0 →
      let p := c.cpu.regs.get .rsp - BitVec.ofNat 64 (i+8) + BitVec.ofNat 64 j
      canonical p = true ∧ c.authority.writable p := by
  intro i fit j width _
  have room : i < 48 := fit
  let off := 1264 - (i+8)
  have valid : off+j < 1264 := by dsimp [off]; omega
  have addr : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i+8) + BitVec.ofNat 64 j =
      (frame c.cpu).base + BitVec.ofNat 64 (off+j) := by
    change c.cpu.regs.get .rsp - BitVec.ofNat 64 (i+8) + BitVec.ofNat 64 j =
      c.cpu.regs.get .rsp - 1264#64 + BitVec.ofNat 64 (off+j)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    dsimp [off]
    omega
  dsimp only
  rw [addr]
  exact c.stackWrite _ (caller_region_contains_offset _ (frame_valid c) _ valid)

private def shrink : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 200#64), 7⟩

private def captureArgs : List Instr := [move .rbx .rsi, move .rbp .rdi, exponentLea]

def captureTrace (base stack : Val) : List Event :=
  pushTrace base stack saveSlots ++ [(base+10#64, shrink, [])] ++ setupTrace (base+17#64) captureArgs

theorem append_allowed {base : Val} {auth : Authority} {off : Nat} {s t u : Cpu}
    {front back : List Instr} {a b : List Event}
    (first : AllowedPacket base auth off front s a t)
    (last : AllowedPacket base auth (off+(front.map Instr.len).sum) back t b u) :
    AllowedPacket base auth off (front++back) s (a++b) u := by
  induction front generalizing off s a with
  | nil => obtain ⟨rfl,rfl⟩ := first; simpa using last
  | cons instr tail ih =>
    obtain ⟨data, more, pc, live, obs, rights, rfl, next⟩ := first
    refine ⟨data, more++b, pc, live, obs, rights, rfl, ih next ?_⟩
    simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using last

theorem capture_path {base : Val} (c : Invocation base) :
    LinkedReplay (family base) c.authority c.cpu (captureTrace base (c.cpu.regs.get .rsp)) (execute capture c.cpu) := by
  let afterPush := saveSlots.foldl saveRegister c.cpu
  let afterShrink := step shrink afterPush
  have pc₀ : c.cpu.rip = base+BitVec.ofNat 64 0 := by simpa using c.pc
  have push := push_packet c saveSlots c.cpu 0 c.active pc₀ (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) (capture_safe c)
  have before : afterPush.rip = base+10#64 := by
    change (saveSlots.foldl saveRegister c.cpu).rip = _
    simp [saveSlots, saveRegister, c.pc, BitVec.add_assoc]
  have active : afterPush.ms = none := by
    change (saveSlots.foldl saveRegister c.cpu).ms = _
    exact c.active
  have larger : afterShrink.rip = base+17#64 ∧ afterShrink.ms = none ∧ wrapperObserves afterPush shrink = some [] := by
    simp [afterShrink, shrink, wrapperObserves, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, active, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, before, BitVec.add_assoc]
  have mid : AllowedPacket base c.authority 10 [shrink] afterPush [(base+10#64, shrink, [])] afterShrink := by
    exact ⟨[], [], before, active, larger.2.2, ⟨fetch_rights c before (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel), by simp⟩, by rw [before], rfl, rfl⟩
  have tail := setup_allowed c (off := 17) (ops := captureArgs) (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) larger.1 larger.2.1
  rw [larger.1] at tail
  have first : AllowedPacket base c.authority 0 ((saveSlots.map pushReg) ++ [shrink]) c.cpu
      (pushTrace base (c.cpu.regs.get .rsp) saveSlots ++ [(base+10#64, shrink, [])]) afterShrink := by
    rw [c.pc] at push
    exact append_allowed push mid
  have all := append_allowed first tail
  have captured : execute capture c.cpu = execute captureArgs afterShrink := by
    change execute ((saveSlots.map pushReg ++ [shrink]) ++ captureArgs) c.cpu = _
    have save : execute (saveSlots.map pushReg) c.cpu = afterPush :=
      run_save_registers saveSlots c.cpu c.active
    rw [execute_append, execute_append, save]
    rfl
  rw [captured]
  exact wrapper_run c capture_packet (loaded_wrapper c) all

end Crypto.BlsFp2Sqrt.X86_64
