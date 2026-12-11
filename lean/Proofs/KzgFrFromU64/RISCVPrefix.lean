import Proofs.KzgFrFromU64.RISCVInvocation
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.Kzg.FrFromU64.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_write caller_region_read)
open Crypto.RISCV64 (Addr CPU Reg Access Width)
open Crypto.Poly1305.RISCV64 (Op DataGrants execute dataGrants_append checkFragment)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)

private abbrev lift := Crypto.AES128CTR.RISCV64.Op.core

theorem phase_grants {size : Nat} {rs ws : List Reg} {ops : List Op} {s : CPU}
    (windows : SizedWindows size rs ws s) (checked : sizedPhaseChecked size rs ws (ops.map lift) = true) :
    DataGrants ops s := by
  have bridge : ∀ (steps : List Op) (cpu : CPU),
      Crypto.AES128CTR.RISCV64.DataGrants (steps.map lift) cpu ↔ DataGrants steps cpu := by
    intro steps cpu
    induction steps generalizing cpu with
    | nil => rfl
    | cons first later ih =>
      simp only [List.map_cons, Crypto.AES128CTR.RISCV64.DataGrants, DataGrants, ih,
        Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step]
  exact (bridge ops s).mp (sized_phase_grants windows checked)

theorem permitted_after (ops : List Op) (s : CPU) (access : Access)
    (allowed : access.permitted s.mem = true) : access.permitted (execute ops s).mem = true := by
  induction ops generalizing s with
  | nil => exact allowed
  | cons first rest ih =>
    exact ih (first.step s) (Crypto.AES128CTR.RISCV64.Op.permitted_after (.core first) s access allowed)

theorem framing_aligned {base : Addr} (c : Invocation base) : (frameBase c.cpu).toNat % 8 = 0 := by
  have value : (frameBase c.cpu).toNat = (c.cpu.reg 2#5).toNat - 144 := stack_sub 144 (by have := c.stackRoom; omega)
  rw [value]
  have aligned := c.stackAlign
  have room := c.stackRoom
  omega

private theorem frame_write {base : Addr} (c : Invocation base) (off : Nat) (alignment : off % 8 = 0)
    (fits : off + 8 ≤ 144) :
    (Access.write (frameBase c.cpu + BitVec.ofNat 64 off) .double).permitted c.cpu.mem = true := by
  have stores := c.local_region
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ (localRegion c.cpu) stores.1
    (fun p inLocal => c.writeStack p (stores.2 p inLocal)) off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have aligned := framing_aligned c
  omega

private theorem prologue_grants {base : Addr} (c : Invocation base) : DataGrants prologue c.cpu := by
  have windows : SizedWindows 144 [] [2#5] (reserve c.cpu) := by
    constructor
    · simp
    · intro r member off aligned fits
      have reg : r = 2#5 := by simpa using member
      subst r
      rw [reserve_stack]
      exact frame_write c off aligned fits
  have rest := phase_grants (ops := saveStores saved.zipIdx) windows (by decide +kernel)
  rw [prologue_split, dataGrants_append]
  refine ⟨⟨rfl, trivial⟩, ?_⟩
  change DataGrants (saveStores saved.zipIdx) ((scalar (.addi 2 2 (-144#64)) 2).step c.cpu)
  rw [reserve_effect]
  exact rest

theorem framed_stack (s : CPU) : (framed s).reg 2#5 = frameBase s := by
  unfold framed
  change (s.put 2#5 (frameBase s)).reg 2#5 = frameBase s
  simp (config := {decide := true})

private theorem load_keeps_sp (s : CPU) : (loadInput.step s).reg 2#5 = s.reg 2#5 :=
  loadInput.keeps_register s 2#5 (by decide)

private theorem load_keeps_mem (s : CPU) : (loadInput.step s).mem = s.mem := rfl

private theorem load_accesses (s : CPU) :
    (loadInput.accesses s).drop 1 = [Access.read (s.reg 10#5 + 0#64) .double] := rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem literal_grants {base : Addr} (c : Invocation base) : DataGrants prepareOperands (framed c.cpu) := by
  let start := framed c.cpu
  let loaded := loadInput.step start
  have source : start.reg 10#5 = (inputRegion c.cpu).base := by simp [start, framed, CPU.reg, CPU.put, inputRegion]
  have allowance : (Access.read (start.reg 10#5 + 0#64) .double).permitted start.mem = true := by
    rw [BitVec.add_zero, source]
    have read := caller_region_read _ _ c.inputValid c.readInput 0 8 (by change 8 ≤ 8; exact le_rfl)
    have readGrant : (Access.read (inputRegion c.cpu).base .double).permitted c.cpu.mem = true := by
      simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨c.inputAlign, by simpa using read⟩
    rw [show start = execute prologue c.cpu from (frame_enter c.cpu).symm]
    exact permitted_after _ _ _ readGrant
  have windows : SizedWindows 32 [] [2#5] loaded := by
    constructor
    · simp
    · intro r member off aligned fits
      have reg : r = 2#5 := by simpa using member
      subst r
      let a := Access.write (frameBase c.cpu + BitVec.ofNat 64 off) .double
      have store : a.permitted c.cpu.mem = true := frame_write c off aligned (by omega)
      have keep : a.permitted (execute prologue c.cpu).mem = true := permitted_after prologue c.cpu a store
      rw [frame_enter c.cpu] at keep
      have sp : loaded.reg 2#5 = frameBase c.cpu := (load_keeps_sp start).trans (framed_stack c.cpu)
      have mem : loaded.mem = (framed c.cpu).mem := load_keeps_mem start
      rw [sp, mem]
      exact keep
  have rest := phase_grants (ops := prepareOperands.drop 1) windows (by decide +kernel)
  change ((loadInput.accesses start).drop 1).all (fun a => a.permitted start.mem) = true ∧
    DataGrants (prepareOperands.drop 1) loaded
  rw [load_accesses]
  exact ⟨by simpa only [List.all_cons, List.all_nil, Bool.and_true] using allowance, rest⟩

theorem Invocation.prefix_grants {base : Addr} (c : Invocation base) : DataGrants beforeCall c.cpu := by
  rw [beforeCall, dataGrants_append]
  exact ⟨prologue_grants c, (frame_enter c.cpu).symm ▸ literal_grants c⟩

theorem prefix_checked : checkFragment riscvInstructions 0 beforeCall = true := by decide +kernel
theorem suffix_checked : checkFragment riscvInstructions 56 afterCall = true := by decide +kernel

structure Prepared (s : CPU) (base : Addr) : Prop where
  pc : (called s).pc = multiplyBase base
  link : (called s).reg 1#5 = continueAt base
  sp : (called s).reg 2#5 = frameBase s
  left : (called s).reg 10#5 = frameBase s
  right : (called s).reg 11#5 = (radixRegion base).base
  output : (called s).reg 12#5 = s.reg 11#5
  memory : (called s).mem = writeWords (frameMemory s) (frameBase s) (inputWord (inputValue (framed s))) 4

theorem at_call {base : Addr} (c : Invocation base) : (entered c.cpu).pc = base + 52#64 := by
  change c.cpu.pc + 28#64 + 24#64 = _
  rw [c.pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 16000 in
theorem prepared {base : Addr} (c : Invocation base) : Prepared c.cpu base := by
  have step := call_effect base (entered c.cpu) (at_call c)
  have jump : called c.cpu = { (entered c.cpu).put 1#5 (continueAt base) with pc := multiplyBase base } := step
  constructor <;> rw [jump] <;>
    simp (config := {decide := true}) [entered, literal, framed_stack, framed, CPU.put, CPU.reg, c.pc, radixRegion, riscvR2Offset, BitVec.add_assoc]

end Crypto.Kzg.FrFromU64.RISCV64
