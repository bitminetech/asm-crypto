import Proofs.Secp256k1PointMul.X86EntryAcc

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad (read_word_on)
open Crypto.P256.PointLoad.X86_64 (permits_read)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint regionSlice_subset regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (savedOffset pushedMemory returnSlots restoredState restored_stack_and_link
  restored_register restored_live frame_saved_word frame_saved_memory)
open Crypto.Poly1305.X86_64 (DataGrants popData readWord return_observations data_grants_of_events caller_leave_execution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem saved_before_rounds {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) (i : Fin 6) :
    (entered s).mem.readSize .q ((saved s).base + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  obtain ⟨_, _, _, saveMem⟩ := save_entry c
  obtain ⟨_, _, _, ptrMem⟩ := point_pointers c
  obtain ⟨_, _, _, copied⟩ := copy_initial c
  obtain ⟨_, _, _, _, _, zeroLeft⟩ := zero_initial_x c
  obtain ⟨_, _, _, one⟩ := copy_initial_y c
  obtain ⟨_, _, _, _, _, zeroRight⟩ := zero_initial_z c
  obtain ⟨_, _, _, _, seedMem⟩ := entered_boundary c
  have apart : (regionSlice (frame s) 0 856).Disjoint (saved s) := by
    rw [saved_slice]
    exact regionSlices_disjoint _ 0 856 864 48 c.stackRead.valid (by decide) (by change 912 ≤ 912; decide)
  have valid : (saved s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ 864 48 c.stackRead.valid (by change 912 ≤ 912; decide)
  have same p (hit : (saved s).Contains p) :
      (byteView (entered s).mem).cells p = (byteView (savedCPU s).mem).cells p := by
    have away : ¬(regionSlice (frame s) 0 856).Contains p := fun near => apart p ⟨near, hit⟩
    have x : ¬(regionSlice (frame s) 568 32).Contains p := fun near =>
      away (regionSlice_subset _ 568 32 0 856 c.stackRead.valid
        (by decide) (by decide) (by change 856 ≤ 912; decide) p near)
    have z : ¬(regionSlice (frame s) 632 32).Contains p := fun near =>
      away (regionSlice_subset _ 632 32 0 856 c.stackRead.valid
        (by decide) (by decide) (by change 856 ≤ 912; decide) p near)
    simp only [byteView, Arm64.Memory.ofFn]
    rw [seedMem, zeroRight p z, one.except p away, zeroLeft p x, copied.except p away, ptrMem]
  have observed := read_word_on valid same (savedOffset i) (by change 8 * (5 - i.val) + 8 ≤ 48; omega)
  have initial : (savedCPU s).mem.readSize .q ((saved s).base + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
    change (execute saveCode s).mem.readSize .q _ = _
    rw [saveMem, ← frame_saved_memory .entry s]
    exact frame_saved_word .entry s i
  rw [byteView_read64, observed, ← byteView_read64]
  exact initial

private theorem clear_effect (s : Cpu) (live : s.ms = none) :
    (step clearStatus s).ms = none ∧ (step clearStatus s).regs.get .rsp = s.regs.get .rsp ∧
      (step clearStatus s).mem = s.mem ∧ (step clearStatus s).regs.get .rax = 0 := by
  simp (config := {decide := true}) [clearStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Operand.locked, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc, Regs.get_set_ne]

theorem restore_observations (s : Cpu) (live : s.ms = none) :
    Crypto.Poly1305.X86_64.dataEvents restoreCode s =
      some (popData returnSlots (s.regs.get .rsp + 296#64)) := by
  have ⟨next, stack, _, _⟩ := clear_effect s live
  have rest := return_observations (step clearStatus s) 296#64 7 next
  rw [stack] at rest
  have clear : Crypto.Poly1305.X86_64.localAccesses s clearStatus = some [] := rfl
  simp only [restoreCode, Crypto.Poly1305.X86_64.dataEvents, clear, Option.bind_some, rest,
    Option.map_some, List.nil_append]

theorem restore_grants {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (live : t.ms = none) (sp : t.regs.get .rsp = s.regs.get .rsp - 344#64) :
    DataGrants a restoreCode t := by
  have released : t.regs.get .rsp + 296#64 = (saved s).base := by
    rw [sp]
    change s.regs.get .rsp - 344#64 + 296#64 = s.regs.get .rsp - 48#64
    bv_omega
  have data := restore_observations t live
  change Crypto.Poly1305.X86_64.dataEvents restoreCode t = _ at data
  rw [released] at data
  apply data_grants_of_events data
  intro event inside
  have addresses :
      popData returnSlots (saved s).base = (List.range 7).map
        (fun i => readWord ((saved s).base + BitVec.ofNat 64 (8 * i))) := by
    rw [show List.range 7 = [0,1,2,3,4,5,6] from rfl]
    simp [popData, returnSlots, BitVec.add_assoc]
  rw [addresses] at inside
  obtain ⟨i, fit, rfl⟩ := List.mem_map.mp inside
  have bounded := List.mem_range.mp fit
  by_cases link : i = 6
  · subst i
    have addr : (saved s).base + BitVec.ofNat 64 (8 * 6) = (returnSlot s).base := by
      change s.regs.get .rsp - 48#64 + 48#64 = s.regs.get .rsp
      exact BitVec.sub_add_cancel _ _
    rw [addr]
    simpa only [readWord, BitVec.add_zero] using permits_read c.returnRead 0 8 (by change 8 ≤ 8; decide)
  · have fit : 864 + 8 * i + 8 ≤ 912 := by omega
    have addr : (saved s).base + BitVec.ofNat 64 (8 * i) =
        (frame s).base + BitVec.ofNat 64 (864 + 8 * i) := by
      change s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * i) =
        s.regs.get .rsp - 912#64 + BitVec.ofNat 64 (864 + 8 * i)
      rw [BitVec.ofNat_add]
      bv_omega
    rw [addr]
    exact permits_read c.stackRead _ _ fit

structure Restored (s before after : Cpu) : Prop where
  stack : after.regs.get .rsp = s.regs.get .rsp + 8#64
  pc : after.rip = s.mem.readSize .q (s.regs.get .rsp)
  registers : ∀ i : Fin 6, after.regs.get (savedReg i) = s.regs.get (savedReg i)
  memory : after.mem = before.mem
  live : after.ms = none
  success : after.regs.get .rax = 0

theorem restore_effect {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) (live : t.ms = none)
    (link : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp))
    (words : ∀ i : Fin 6, t.mem.readSize .q ((saved s).base + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) :
    Restored s t (execute restoreCode t) := by
  have address : t.regs.get .rsp + 296#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have canonicalLink : canonical (t.mem.readSize .q (t.regs.get .rsp + 296#64 + 48#64)) = true := by
    rw [address, link]
    exact c.returnCanonical
  let u := step clearStatus t
  have ⟨next, kept, memory, zero⟩ := clear_effect t live
  have can : canonical (u.mem.readSize .q (u.regs.get .rsp + 296#64 + 48#64)) = true := by
    rw [show u.regs.get .rsp = _ from kept, show u.mem = _ from memory]
    exact canonicalLink
  have effect := caller_leave_execution u 296#64 7 next can
  change Restored s t (execute (Crypto.HMACSHA256.X86_64.returnCode 296#64 7) u)
  rw [effect]
  obtain ⟨sp, pc, mem⟩ := restored_stack_and_link u 296#64 7
  have stk : u.regs.get .rsp = t.regs.get .rsp := kept
  have mm : u.mem = t.mem := memory
  rw [stk] at sp
  rw [stk, mm] at pc
  refine ⟨?_, ?_, ?_, mem.trans mm, (restored_live u 296#64 7).trans next,
    (Crypto.HMACSHA256.X86_64.restored_status u 296#64 7).trans zero⟩
  · rw [sp, stack]
    bv_omega
  · rw [pc, address, link]
  · intro i
    rw [restored_register, stk, mm, stack]
    have savedAt : s.regs.get .rsp - 344#64 + 296#64 = (saved s).base := by
      change s.regs.get .rsp - 344#64 + 296#64 = s.regs.get .rsp - 48#64
      bv_omega
    exact savedAt ▸ words i

end Crypto.Secp256k1.PointMul.X86_64
