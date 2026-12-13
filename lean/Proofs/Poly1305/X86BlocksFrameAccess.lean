import Proofs.Poly1305.X86BlocksAccess

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (DataByte operandAccess)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister returnCode returnSlots popInstruction
  restoreSlot releaseFrame release_step pop_step)

def pushData : List (GPR × Nat) → Word → List DataAccess
  | [], _ => []
  | _ :: tail, sp => writeWord (sp - 8#64) :: pushData tail (sp - 8#64)

theorem push_observations (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    dataEvents (slots.map fun (r, len) => ⟨.push .q (.reg r), len⟩) s =
      some (pushData slots (s.regs.get .rsp)) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot other ih =>
    have transition : step ⟨.push .q (.reg slot.1), slot.2⟩ s = saveRegister s slot :=
      Crypto.HMACSHA256.X86_64.run_save_registers [slot] s live
    have memory : localAccesses s ⟨.push .q (.reg slot.1), slot.2⟩ =
        some [writeWord (s.regs.get .rsp - 8#64)] := rfl
    simp only [List.map_cons, dataEvents, memory, Option.bind_some, transition, ih _ live,
      Option.map_some, List.singleton_append, pushData]
    have ptr : (saveRegister s slot).regs.get .rsp = s.regs.get .rsp - 8#64 := by
      simp only [saveRegister, Regs.get_set_same]
    have later := ih (saveRegister s slot) (show (saveRegister s slot).ms = none from live)
    change Option.map _ (dataEvents (other.map fun (r, len) => ⟨.push .q (.reg r), len⟩) (saveRegister s slot)) = _
    rw [later, ptr]
    rfl

def popData : List (GPR × Nat) → Word → List DataAccess
  | [], sp => [readWord sp]
  | _ :: tail, sp => readWord sp :: popData tail (sp + 8#64)

private theorem pop_observations (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (nonStack : ∀ item ∈ slots, item.1 ≠ .rsp) :
    dataEvents (slots.map popInstruction ++ [⟨.ret, 1⟩]) s = some (popData slots (s.regs.get .rsp)) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    have memory : localAccesses s (popInstruction slot) = some [readWord (s.regs.get .rsp)] := rfl
    have ptr : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      simp only [restoreSlot, Regs.get_set_ne _ _ _ _ (nonStack slot (by simp)), Regs.get_set_same]
    simp only [List.map_cons, List.cons_append, dataEvents, memory, Option.bind_some, pop_step s slot live]
    rw [ih (restoreSlot s slot) (show (restoreSlot s slot).ms = none from live)
      (fun a hit => nonStack a (List.mem_cons_of_mem _ hit)), ptr]
    rfl

theorem save_observations (s : Cpu) (live : s.ms = none) :
    dataEvents saveAndReserve s = some (pushData saveSlots (s.regs.get .rsp)) := by
  unfold saveAndReserve
  rw [dataEvents_append, push_observations _ _ live]
  rfl

theorem return_observations (s : Cpu) (frame : Word) (len : Nat) (live : s.ms = none) :
    dataEvents (returnCode frame len) s = some (popData returnSlots (s.regs.get .rsp + frame)) := by
  have noAccess : localAccesses s ⟨.bin .add .q (.reg .rsp) (.imm frame), len⟩ = some [] := rfl
  simp only [returnCode, List.cons_append, dataEvents, noAccess, Option.bind_some, release_step s frame len live]
  have kept (item : GPR × Nat) (member : item ∈ returnSlots) : item.1 ≠ .rsp := by
    simp only [returnSlots, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [pop_observations returnSlots (releaseFrame s frame len) (show (releaseFrame s frame len).ms = none from live) kept]
  simp only [releaseFrame, Regs.get_set_same, Option.map_some, List.nil_append]

def entryReads (p : Word) : List DataAccess :=
  [readWord p, readWord (p + 8#64), readWord (p + 16#64), readWord (p + 24#64),
   readWord (p + 32#64), readWord (p + 40#64)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5900000 in
private theorem entry_reads (s : Cpu) (live : s.ms = none) :
    dataEvents entryMoves s = some (readWord (s.regs.get .rdx) :: entryReads (s.regs.get .rdi)) := by
  simp (config := {decide := true}) [entryMoves, dataEvents, entryReads, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, operandAccess, readWord, step_mov, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Cpu.readMem, Value.writeView_q, stateOperand, controlOperand, fromReg, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne, BitVec.add_comm]

theorem enter_observations (s : Cpu) (live : s.ms = none) :
    dataEvents blocksEnter s = some
      (pushData saveSlots (s.regs.get .rsp) ++ readWord (s.regs.get .rdx + 8#64) ::
        writeWord (stackFloor s + 16#64) :: readWord (s.regs.get .rdx) :: entryReads (s.regs.get .rdi)) := by
  rw [blocks_enter_partition, dataEvents_append, save_observations s live, run_save_and_reserve s live]
  have entered := (entered_live s).trans live
  have padRead : localAccesses (enteredStack s) loadPad = some [readWord (s.regs.get .rdx + 8#64)] := by
    simp [loadPad, controlOperand, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes, readWord,
      entered_reg s .rdx (by decide), BitVec.add_comm]
  rw [dataEvents, padRead, load_pad_step _ entered]
  have padAccess : localAccesses (padLoaded (enteredStack s)) padStore = some [writeWord (stackFloor s + 16#64)] := by
    simp (config := {decide := true}) [padStore, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes, writeWord,
      padLoaded, enteredStack, Regs.get_set_ne, BitVec.add_comm]
  rw [dataEvents, padAccess, store_pad_step (padLoaded (enteredStack s)) entered]
  rw [entry_reads (padStored (padLoaded (enteredStack s))) entered]
  simp (config := {decide := true}) [padStored, padLoaded, Regs.get_set_ne, entered_reg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4900000 in
theorem stores_observations (s : Cpu) (live : s.ms = none) :
    dataEvents blocksStore s = some [writeWord (s.regs.get .rdi), writeWord (s.regs.get .rdi + 8#64),
      writeWord (s.regs.get .rdi + 16#64)] := by
  simp (config := {decide := true}) [blocksStore, dataEvents, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, operandAccess, writeWord, step_mov, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.writeMem, Cpu.setRip, stateOperand, fromReg, Ea.addr, Ea.offset, Size.bytes, BitVec.add_comm]

theorem finish_observations (s : Cpu) (live : s.ms = none) :
    dataEvents blocksFinish s = some ([writeWord (s.regs.get .rdi), writeWord (s.regs.get .rdi + 8#64),
      writeWord (s.regs.get .rdi + 16#64)] ++ popData returnSlots (s.regs.get .rsp + 24#64)) := by
  obtain ⟨_, registers, running, _⟩ := blocks_store s live
  rw [blocksFinish, dataEvents_append, stores_observations s live]
  change _ = _
  rw [dataEvents, blocks_status_step _ running,
    return_observations (statusSet (execute blocksStore s)) _ _ running]
  simp (config := {decide := true}) [blocksStatus, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, operandAccess, statusSet, registers, Regs.get_set_ne]

end Crypto.Poly1305.X86_64
