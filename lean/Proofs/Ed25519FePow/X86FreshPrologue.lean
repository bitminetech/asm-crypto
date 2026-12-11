import Proofs.Ed25519FePow.X86FreshRounds
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers savedBase savedOffset pushedMemory)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted callerEnter callerStack enteredCaller
  entered_caller_state caller_enter_execution data_grants_append execute_append move move_effect)
open Crypto.X86_64 (DataByte Event savedReg)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

private theorem pushes_granted (slots : List (GPR × Nat)) (access : Authority) (s : Cpu) (live : s.ms = none)
    (permitted : ∀ i < slots.length,
      DataPermitted access ⟨true, s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩) :
    DataGrants access (slots.map fun (r, len) => ⟨.push .q (.reg r), len⟩) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons slot tail ih =>
    let instr : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    let event : DataAccess := ⟨true, s.regs.get .rsp - 8#64, 8⟩
    have exactStep : step instr s = saveRegister s slot := run_save_registers [slot] s live
    refine ⟨⟨[event], rfl, ?_⟩, ?_⟩
    · intro a ha p hp
      obtain rfl := List.mem_singleton.mp ha
      exact permitted 0 (by simp) p hp
    · rw [show step instr s = _ from exactStep]
      apply ih (saveRegister s slot) live
      intro i hi p hp
      apply permitted (i + 1) (by simp; omega) p
      have pos : (saveRegister s slot).regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) =
          s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1 + 1)) := by
        simp only [saveRegister, Regs.get_set_same]
        rw [BitVec.sub_sub, show 8 * (i + 1 + 1) = 8 * (i + 1) + 8 from Nat.mul_add _ _ _, BitVec.ofNat_add]
        ac_rfl
      simpa only [pos] using hp

theorem stackAddress {s : Cpu} (off distance : Nat) (total : off + distance = 232) :
    (stackArea s).base + BitVec.ofNat 64 off = s.regs.get .rsp - BitVec.ofNat 64 distance := by
  change s.regs.get .rsp - 232#64 + BitVec.ofNat 64 off = _
  have sum : (232#64 : Val) = BitVec.ofNat 64 distance + BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, Nat.add_comm, total]
  rw [sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem outsideStackPart {base : Val} (c : Call base) (p : Val)
    (away : ¬(stackArea c.cpu).Contains p) (off n : Nat) (fits : off+n ≤ (stackArea c.cpu).bytes) :
    n ≤ (p - ((stackArea c.cpu).base + BitVec.ofNat 64 off)).toNat := by
  let r := regionSlice (stackArea c.cpu) off n
  have extent := regionSlice_valid (stackArea c.cpu) off n c.stackValid fits
  exact caller_outside_delta r extent p (fun h => away (regionSlice_inside _ _ _ c.stackValid fits p h))

private theorem save_grants {base : Val} (c : Call base) : DataGrants c.auth powerSave c.cpu := by
  unfold powerSave callerEnter
  rw [data_grants_append]
  refine ⟨pushes_granted saveSlots c.auth c.cpu c.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  intro i fits
  change i < 6 at fits
  rw [← stackAddress (232 - 8 * (i + 1)) (8 * (i + 1)) (by omega)]
  exact c.stackData true (232 - 8 * (i + 1)) 8 (by omega)

def saved (s : Cpu) := execute powerSave s

structure Prologue {base : Val} (c : Call base) (s : Cpu) : Prop where
  observed : LinkedReplay base c.auth c.cpu (publicEvents powerSave c.cpu) s
  live : s.ms = none
  pc : s.rip = base + 14#64
  regs : s.regs = c.cpu.regs.set .rsp (localStack c.cpu)
  mem : s.mem = pushedMemory c.cpu 6

theorem Prologue.path {base : Val} {c : Call base} {s : Cpu} (h : Prologue c s) :
    Path base c.auth c.cpu s := ⟨_, h.observed⟩

theorem prologue {base : Val} (c : Call base) : Prologue c (saved c.cpu) := by
  have out : saved c.cpu = enteredCaller c.cpu 104#64 4 :=
    caller_enter_execution c.cpu 104#64 4 c.live
  have ⟨live, pc, regs, mem⟩ := entered_caller_state c.cpu 104#64 4
  have awake : (saved c.cpu).ms = none := by rw [out, live, c.live]
  refine ⟨fragment_observed (off := 0) (ops := powerSave) (by decide +kernel) ?_ c.wrapper c.wrapperCode (save_grants c) awake,
    awake, ?_, ?_, out ▸ mem⟩
  · rw [BitVec.add_zero]
    exact c.entry
  · rw [out, pc, c.entry]
    rfl
  · rw [out, regs, localStack_sub]
    congr 1
    simp [callerStack, BitVec.sub_sub]

theorem prologue_outside {base : Val} {c : Call base} {s : Cpu}
    (h : Prologue c s) (p : Val) (away : ¬(stackArea c.cpu).Contains p) :
    s.mem.read p = c.cpu.mem.read p := by
  rw [h.mem, ← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry]
  apply Crypto.HMACSHA256.X86_64.frame_saved_outside .entry
  rw [savedBase, ← stackAddress 184 48 (by decide)]
  exact outsideStackPart c p away 184 48 (by change 232 ≤ 232; decide)

theorem prologue_saves {base : Val} {c : Call base} {s : Cpu}
    (h : Prologue c s) (i : Fin 6) :
    s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = c.cpu.regs.get (savedReg i) := by
  rw [h.mem, ← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry]
  exact Crypto.HMACSHA256.X86_64.frame_saved_word .entry c.cpu i

def exchanged (s : Cpu) := execute [move .rbx .rdx, move .r13 .rsi] s

theorem exchanged_effect (s : Cpu) (live : s.ms = none) :
    exchanged s = {s with regs := (s.regs.set .rbx (s.regs.get .rdx)).set .r13 (s.regs.get .rsi), rip := s.rip + 6#64} := by
  let mid := step (move .rbx .rdx) s
  have first := move_effect s .rbx .rdx live
  have active : mid.ms = none := (congrArg Cpu.ms first).trans live
  change step (move .r13 .rsi) mid = _
  rw [move_effect mid .r13 .rsi active, show mid = _ from first,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsi), BitVec.add_assoc]
  rfl

def exchangeCode := [move .rbx .rdx, move .r13 .rsi]

theorem exchange_observed {base : Val} {c : Call base} {s : Cpu} (h : Prologue c s) :
    LinkedReplay base c.auth s (publicEvents exchangeCode s) (exchanged s) := by
  exact fragment_observed (off := 14) (ops := exchangeCode)
    (by decide +kernel) h.pc (h.path.keepsCode c.wrapperCode c.wrapper) c.wrapperCode
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ ((congrArg Cpu.ms (exchanged_effect s h.live)).trans h.live)

theorem exchange_path {base : Val} {c : Call base} {s : Cpu} (h : Prologue c s) :
    Path base c.auth s (exchanged s) := ⟨_, exchange_observed h⟩

private theorem pushes_events_eq (slots : List (GPR × Nat)) {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    let ops := slots.map fun (r, len) => ⟨.push .q (.reg r), len⟩
    publicEvents ops s = publicEvents ops t ∧
      (execute ops s).rip = (execute ops t).rip ∧ (execute ops s).regs.get .rsp = (execute ops t).regs.get .rsp := by
  induction slots generalizing s t with
  | nil => exact ⟨rfl, pc, sp⟩
  | cons slot tail ih =>
    let instr : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have a : step instr s = saveRegister s slot := run_save_registers [slot] s sl
    have b : step instr t = saveRegister t slot := run_save_registers [slot] t tl
    rcases ih (s := saveRegister s slot) (t := saveRegister t slot) sl tl
        (by simp only [saveRegister, pc]) (by simp only [saveRegister, Regs.get_set_same, sp]) with
      ⟨seen, donePC, doneSP⟩
    refine ⟨?_, ?_, ?_⟩
    · change (s.rip, instr, [⟨true, s.regs.get .rsp - 8#64, 8⟩]) ::
          publicEvents (tail.map fun (r, len) => ⟨.push .q (.reg r), len⟩) (step instr s) =
        (t.rip, instr, [⟨true, t.regs.get .rsp - 8#64, 8⟩]) ::
          publicEvents (tail.map fun (r, len) => ⟨.push .q (.reg r), len⟩) (step instr t)
      rw [pc, sp, a, b, seen]
    · simpa only [List.map_cons, execute, List.foldl_cons, instr, a, b] using donePC
    · simpa only [List.map_cons, execute, List.foldl_cons, instr, a, b] using doneSP

theorem save_events_eq {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents powerSave s = publicEvents powerSave t := by
  obtain ⟨seen, afterPC, _⟩ := pushes_events_eq saveSlots sl tl pc sp
  unfold powerSave callerEnter
  rw [publicEvents_append, publicEvents_append, seen]
  simp only [publicEvents]
  rw [afterPC]
  rfl

theorem exchange_events_eq {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none) (pc : s.rip = t.rip) :
    publicEvents exchangeCode s = publicEvents exchangeCode t := by
  change [(s.rip, move .rbx .rdx, []), ((step (move .rbx .rdx) s).rip, move .r13 .rsi, [])] =
    [(t.rip, move .rbx .rdx, []), ((step (move .rbx .rdx) t).rip, move .r13 .rsi, [])]
  rw [move_effect _ _ _ sl, move_effect _ _ _ tl, pc]

end Crypto.Ed25519.FePow.X86_64
