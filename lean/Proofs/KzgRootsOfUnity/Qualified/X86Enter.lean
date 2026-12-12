import Proofs.KzgRootsOfUnity.Qualified.X86Regions
import Proofs.KzgFrPow.X86RoundGrants
import Proofs.HMACSHA256.X86FrameMemory

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted push_grants pushInstruction)
open Crypto.Kzg.FrPow.X86_64 (region_data)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (saveRegister enteredFrame frame_saved_outside)

theorem frame_register (s : Cpu) (r : GPR) (other : GPR.rsp ≠ r) :
    (afterRootFrame s).regs.get r = s.regs.get r := by
  simp only [afterRootFrame, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    Regs.get_set_ne _ _ _ _ other]

theorem frame_pc (s : Cpu) : (afterRootFrame s).rip = s.rip + 14#64 := by
  simp only [afterRootFrame, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
  rfl

private theorem frame_stack (s : Cpu) : (afterRootFrame s).regs.get .rsp = locals s := by
  simp only [afterRootFrame, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    Regs.get_set_same, BitVec.sub_sub]
  rfl

theorem frame_live (s : Cpu) : (afterRootFrame s).ms = s.ms := by
  simp only [afterRootFrame, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister]

theorem data_grants_append {a : Authority} (left right : List Instr) (s : Cpu) :
    DataGrants a (left ++ right) s ↔ DataGrants a left s ∧ DataGrants a right (execute left s) := by
  induction left generalizing s with
  | nil => simp [DataGrants, execute]
  | cons op rest ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

theorem regular_grants {a : Authority} {ops : List Instr} {s : Cpu}
    (permission : Crypto.Poly1305.X86_64.DataGrants a ops s) : DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    obtain ⟨⟨accesses, lookup, allowed⟩, remaining⟩ := permission
    refine ⟨?_, ih remaining⟩
    by_cases selected : isPure op
    · exact ⟨[], by simp [rootAccesses, selected], by simp⟩
    · exact ⟨accesses, by simp [rootAccesses, selected, lookup], allowed⟩

theorem stack_data {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order)
    (write : Bool) (off width : Nat) (room : off + width ≤ 328) :
    DataPermitted c.authority ⟨write, (stackArea s).base + BitVec.ofNat 64 off, width⟩ := by
  apply region_data c.authority _ c.stackValid write _ off width room
  cases write
  · exact fun p inside => c.readable p (.inr (.inl inside))
  · exact fun p inside => c.writable p (.inl inside)

private theorem entryData {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) :
    DataGrants c.authority (enter ++ [bsr]) s := by
  let top := (stackArea s).base + 280#64
  have stack : s.regs.get .rsp = top + BitVec.ofNat 64 (8 * saveSlots.length) := by
    change s.regs.get .rsp = (s.regs.get .rsp - 328#64) + 280#64 + 48#64
    rw [BitVec.add_assoc]
    exact (BitVec.sub_add_cancel _ _).symm
  have frame : Crypto.Poly1305.X86_64.DataGrants c.authority (saveSlots.map pushInstruction) s :=
    push_grants saveSlots top s c.live stack (by
      intro offset hit
      change DataPermitted c.authority ⟨true, (stackArea s).base + 280#64 + BitVec.ofNat 64 offset, 8⟩
      rw [BitVec.add_assoc]
      change DataPermitted c.authority ⟨true, (stackArea s).base + (BitVec.ofNat 64 280 + BitVec.ofNat 64 offset), 8⟩
      rw [← BitVec.ofNat_add]
      exact stack_data c true (280 + offset) 8 (by change offset + 8 ≤ 48 at hit; omega))
  change DataGrants c.authority ((saveSlots.map pushInstruction) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩, Crypto.Poly1305.X86_64.move .rbx .rsi,
      ⟨.mov .q (.reg .rbp) (.mem {base := some .rdi}), 3⟩, bsr]) s
  rw [data_grants_append]
  have known : orderArea s ∈ fixedRegions base s := by simp [fixedRegions]
  have orderRights := region_data c.authority (orderArea s) (c.fixedValid _ known) false
    (fun p h => c.readable p (.inl ⟨_, known, h⟩)) 0 8 (by change 8 ≤ 8; decide)
  let pushed := execute (List.map pushInstruction saveSlots) s
  have pushEq : pushed = saveSlots.foldl saveRegister s :=
    Crypto.HMACSHA256.X86_64.run_save_registers saveSlots s c.live
  have pLive : pushed.ms = none := by
    rw [pushEq]
    exact c.live
  have sub : step ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ pushed = afterRootFrame s := by
    rw [step_sub_reg_imm _ _ _ pLive, Value.writeView_q, Value.trunc_q, pushEq]
    simp [afterRootFrame, Cpu.getReg, Flags.subResult, Value.trunc_q]
  have move := Crypto.Poly1305.X86_64.move_effect (afterRootFrame s) .rbx .rsi
    ((frame_live s).trans c.live)
  refine ⟨regular_grants frame, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ?_, ⟨[], rfl, by simp⟩, trivial⟩
  change ∃ data, rootAccesses (step (Crypto.Poly1305.X86_64.move .rbx .rsi)
    (step ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ pushed))
      ⟨.mov .q (.reg .rbp) (.mem {base := some .rdi}), 3⟩ = some data ∧ _
  rw [sub, move]
  refine ⟨[⟨false, s.regs.get .rdi, 8⟩], ?_, ?_⟩
  · simp (config := {decide := true}) [rootAccesses, isPure, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne, frame_register]
  · intro a seen p hit
    rcases List.mem_singleton.mp seen with rfl
    exact orderRights p (by simpa [orderArea] using hit)

structure ScanReady (base : Val) (authority : Authority) (s out : Cpu) (k : Nat) : Prop where
  path : LinkedReplay base authority s (publicEvents (enter ++ [bsr]) s) out
  rip : out.rip = base + 0x18#64
  stack : out.regs.get .rsp = locals s
  output : out.regs.get .rbx = s.regs.get .rsi
  count : out.regs.get .rbp = BitVec.ofNat 64 (2 ^ k)
  shift : out.regs.get .rcx = BitVec.ofNat 64 k
  live : out.ms = none
  memory : out.mem = (afterRootFrame s).mem

private theorem enter_registers {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) :
    (enteredState s).regs.get .rbx = s.regs.get .rsi ∧
      (enteredState s).regs.get .rbp = BitVec.ofNat 64 order ∧ (enteredState s).regs.get .rsp = locals s := by
  have same : (afterRootFrame s).mem.readSize .q (s.regs.get .rdi) = s.mem.readSize .q (s.regs.get .rdi) := by
    apply Mem.readN_congr _ _ _ 8
    intro i fit
    have fixed : orderArea s ∈ fixedRegions base s := by simp [fixedRegions]
    have input := caller_region_contains_offset _ (c.fixedValid _ fixed) i fit
    have bounds : (savedArea s).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid
      (by change 280 + 48 ≤ 328; decide)
    have saved : (savedArea s).base = Crypto.HMACSHA256.X86_64.savedBase s := by
      change s.regs.get .rsp - 328#64 + 280#64 = s.regs.get .rsp - 48#64
      rw [show (328#64 : Val) = 48#64 + 280#64 by rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    have separate : ¬(savedArea s).Contains (s.regs.get .rdi + BitVec.ofNat 64 i) := by
      intro hit
      exact c.stackFixed _ fixed _ ⟨regionSlice_inside _ _ _ c.stackValid
        (by change 280 + 48 ≤ 328; decide) _ hit, input⟩
    have outside := caller_outside_delta _ bounds _ separate
    rw [saved] at outside
    exact frame_saved_outside .entry s _ outside
  simp (config := {decide := true}) [enteredState, frame_register, frame_stack, same, c.input]

def afterScan (s : Cpu) : Cpu := step bsr (enteredState s)

theorem entered_scan {base : Val} {s : Cpu} {k : Nat} (c : ScopedInvocation base s (2 ^ k)) (upper : k ≤ 32) :
    ScanReady base c.authority s (afterScan s) k := by
  obtain ⟨savedOutput, savedSize, rsp⟩ := enter_registers c.toInvocation
  have original : (enteredState s).regs.get .rbp = BitVec.ofNat 64 (2 ^ k) := savedSize
  have live : (enteredState s).ms = none := (frame_live s).trans c.live
  obtain ⟨regs, rip, memory, active⟩ := bsr_effect _ k upper live original
  have here : (enteredState s).rip = base + 20#64 := by
    change (afterRootFrame s).rip + 6#64 = _
    rw [frame_pc, c.pc, BitVec.add_assoc]
    rfl
  have code : Wrapper.roots.checkFragment 0 (enter ++ [bsr]) = true := by decide +kernel
  have effect : execute (enter ++ [bsr]) s = afterScan s := by
    rw [Crypto.Poly1305.X86_64.execute_append, entered_effect _ c.live]
    rfl
  have walk := fragment_replay code (by simpa using c.pc) (c.image .roots) (c.code .roots)
    (entryData c.toInvocation) (effect.symm ▸ active)
  rw [effect] at walk
  refine ⟨walk, ?_, ?_, ?_, ?_, ?_, active, memory⟩
  · change (step bsr (enteredState s)).rip = _
    rw [rip, here, BitVec.add_assoc]
    rfl
  · change (step bsr (enteredState s)).regs.get .rsp = _
    rw [regs]
    simpa using rsp
  · change (step bsr (enteredState s)).regs.get .rbx = _
    rw [regs]
    simpa using savedOutput
  · change (step bsr (enteredState s)).regs.get .rbp = _
    rw [regs]
    simpa using original
  · change (step bsr (enteredState s)).regs.get .rcx = _
    rw [regs]
    simp

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
