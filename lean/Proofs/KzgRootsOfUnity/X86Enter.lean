import Proofs.KzgRootsOfUnity.X86Resources
import Proofs.KzgFrInverse.X86Prefix

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted push_grants pushInstruction)
open Crypto.Kzg.FrInverse.X86_64 (region_data powerFrame afterPowerFrame power_frame_stack power_frame_regs
  power_frame_pc power_frame_live)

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
    (write : Bool) (off width : Nat) (room : off + width ≤ 296) :
    DataPermitted c.authority ⟨write, (stackArea s).base + BitVec.ofNat 64 off, width⟩ := by
  apply region_data c.authority _ c.stackValid write _ off width room
  cases write
  · exact fun p inside => c.readable p (.inr (.inl inside))
  · exact fun p inside => c.writable p (.inl inside)

private theorem entryData {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) :
    DataGrants c.authority (enter ++ [bsr]) s := by
  let top := (stackArea s).base + 248#64
  have stack : s.regs.get .rsp = top + BitVec.ofNat 64 (8 * saveSlots.length) := by
    change s.regs.get .rsp = (s.regs.get .rsp - 296#64) + 248#64 + 48#64
    rw [BitVec.add_assoc]
    exact (BitVec.sub_add_cancel _ _).symm
  have frame : Crypto.Poly1305.X86_64.DataGrants c.authority (saveSlots.map pushInstruction) s :=
    push_grants saveSlots top s c.live stack (by
      intro offset hit
      change DataPermitted c.authority ⟨true, (stackArea s).base + 248#64 + BitVec.ofNat 64 offset, 8⟩
      rw [BitVec.add_assoc]
      change DataPermitted c.authority ⟨true, (stackArea s).base + (BitVec.ofNat 64 248 + BitVec.ofNat 64 offset), 8⟩
      rw [← BitVec.ofNat_add]
      exact stack_data c true (248 + offset) 8 (by change offset + 8 ≤ 48 at hit; omega))
  change DataGrants c.authority ((saveSlots.map pushInstruction) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩, Crypto.Poly1305.X86_64.move .rbx .rdi,
      Crypto.Poly1305.X86_64.move .rbp .rsi, bsr]) s
  rw [data_grants_append]
  exact ⟨regular_grants frame, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

structure ScanReady (base : Val) (authority : Authority) (s out : Cpu) (k : Nat) : Prop where
  path : LinkedReplay base authority s (publicEvents (enter ++ [bsr]) s) out
  rip : out.rip = base + 0x18#64
  stack : out.regs.get .rsp = locals s
  output : out.regs.get .rbx = s.regs.get .rdi
  count : out.regs.get .rbp = BitVec.ofNat 64 (2 ^ k)
  shift : out.regs.get .rcx = BitVec.ofNat 64 k
  live : out.ms = none
  memory : out.mem = (afterPowerFrame s).mem

private theorem enter_registers (s : Cpu) :
    (enteredState s).regs.get .rbx = s.regs.get .rdi ∧ (enteredState s).regs.get .rbp = s.regs.get .rsi ∧
    (enteredState s).regs.get .rsp = locals s := by
  simp (config := {decide := true}) [enteredState, power_frame_regs, power_frame_stack, locals]

def afterScan (s : Cpu) : Cpu := step bsr (enteredState s)

theorem entered_scan {base : Val} {s : Cpu} {k : Nat} (c : Invocation base s (2 ^ k)) (upper : k ≤ 32) :
    ScanReady base c.authority s (afterScan s) k := by
  obtain ⟨savedOutput, savedSize, rsp⟩ := enter_registers s
  have original : (enteredState s).regs.get .rbp = BitVec.ofNat 64 (2 ^ k) := savedSize.trans c.input
  have live : (enteredState s).ms = none := (power_frame_live s).trans c.live
  obtain ⟨regs, rip, memory, active⟩ := bsr_effect _ k upper live original
  have here : (enteredState s).rip = base + 20#64 := by
    change (afterPowerFrame s).rip + 6#64 = _
    rw [power_frame_pc, c.pc, BitVec.add_assoc]
    rfl
  have code : Wrapper.roots.checkFragment 0 (enter ++ [bsr]) = true := by decide +kernel
  have effect : execute (enter ++ [bsr]) s = afterScan s := by
    rw [Crypto.Poly1305.X86_64.execute_append, entered_effect _ c.live]
    rfl
  have walk := fragment_replay code (by simpa using c.pc) (c.image .roots) (c.code .roots)
    (entryData c) (effect.symm ▸ active)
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

end Crypto.Kzg.RootsOfUnity.X86_64
