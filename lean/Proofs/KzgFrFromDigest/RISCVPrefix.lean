import Proofs.KzgFrFromDigest.RISCVInvocation
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.Kzg.FrFromDigest.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_write)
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

private def byteForm : Op → Option (Option Addr)
  | .core (.core (.scalar ⟨.load .byte _ base off, _⟩)) =>
    if base = 11#5 ∧ off.toNat < 32 then some (some off) else none
  | .core (.core (.scalar ⟨.slli .., _⟩)) => some none
  | .core (.core (.scalar ⟨.or .., _⟩)) => some none
  | _ => none

private theorem byteForm_access (op : Op) (s : CPU) (site : Option Addr) (decoded : byteForm op = some site) :
    (op.accesses s).tail = (site.map (fun off => Access.read (s.reg 11#5 + off) .byte)).toList ∧
    ∀ off ∈ site, off.toNat < 32 := by
  cases op with
  | mul | sltu => simp [byteForm] at decoded
  | core ch =>
    cases ch with
    | addImmediateWord => simp [byteForm] at decoded
    | core hm =>
      cases hm with
      | sub | lui | jal => simp [byteForm] at decoded
      | scalar native =>
        obtain ⟨instruction, width⟩ := native
        cases instruction <;> simp [byteForm] at decoded
        case load size dest base offset =>
          cases size <;> simp [byteForm] at decoded
          obtain ⟨⟨rfl, bounds⟩, rfl⟩ := decoded
          exact ⟨rfl, by simpa using bounds⟩
        case slli => subst site; exact ⟨rfl, by simp⟩
        case or => subst site; exact ⟨rfl, by simp⟩


private theorem byte_grants (ops : List Op) (s : CPU)
    (checked : ops.all (fun op => (byteForm op).isSome && !(op.target == some 11#5)) = true)
    (read : ∀ off : Addr, off.toNat < 32 → (Access.read (s.reg 11#5 + off) .byte).permitted s.mem = true) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at checked
    obtain ⟨site, form⟩ := Option.isSome_iff_exists.mp checked.1.1
    have spec := byteForm_access i s site form
    refine ⟨?_, ih _ checked.2 ?_⟩
    · have tails (x : List Access) : x.drop 1 = x.tail := by cases x <;> rfl
      rw [tails, spec.1]
      cases site with
      | none => rfl
      | some off =>
        simp only [Option.map_some, Option.toList_some, List.all_cons, List.all_nil, Bool.and_true]
        exact read off (spec.2 off (by simp))
    · intro off fits
      rw [i.keeps_register s 11#5 checked.1.2]
      exact permitted_after [i] s _ (read off fits)

private theorem literal_grants {base : Addr} (c : Invocation base) : DataGrants prepareOperands (framed c.cpu) := by
  have frameMemEq : (execute prologue c.cpu).mem = (framed c.cpu).mem := congrArg CPU.mem (frame_enter c.cpu)
  have read (off : Addr) (inside : off.toNat < 32) :
      (Access.read ((framed c.cpu).reg 11#5 + off) .byte).permitted (framed c.cpu).mem = true := by
    have address : (framed c.cpu).reg 11#5 = (inputRegion c.cpu).base := by
      simp (config := {decide := true}) [framed, CPU.put, CPU.reg, inputRegion]
    rw [address, ← frameMemEq]
    apply permitted_after
    rw [Access.permitted, show Crypto.RISCV64.Width.byte.bytes = 1 by rfl]
    simp only [Nat.mod_one, BEq.beq, decide_true, Bool.true_and]
    have inInput := Crypto.ARM64.Imported.caller_region_contains_offset _ c.inputValid off.toNat (by exact inside)
    rw [BitVec.ofNat_toNat] at inInput
    exact c.readInput _ inInput
  have load := byte_grants inputLoads _ (by decide +kernel) read
  have frame := input_effect (framed c.cpu)
  have windows : SizedWindows 32 [] [2#5] (execute inputLoads (framed c.cpu)) := by
    constructor
    · simp
    · intro r member off aligned fits
      have reg : r = 2#5 := by simpa using member
      subst r
      rw [frame.stack, frame.memory, framed_stack, ← frameMemEq]
      exact permitted_after prologue c.cpu _ (frame_write c off aligned (by omega))
  rw [prepareOperands, dataGrants_append]
  exact ⟨load, phase_grants windows (by decide +kernel)⟩

theorem Invocation.prefix_grants {base : Addr} (c : Invocation base) : DataGrants beforeCall c.cpu := by
  rw [beforeCall, dataGrants_append]
  exact ⟨prologue_grants c, (frame_enter c.cpu).symm ▸ literal_grants c⟩

theorem prefix_checked : checkFragment riscvInstructions 0 beforeCall = true := by decide +kernel
theorem suffix_checked : checkFragment riscvInstructions 350 afterCall = true := by decide +kernel

structure Prepared (s : CPU) (base : Addr) : Prop where
  pc : (called s).pc = multiplyBase base
  link : (called s).reg 1#5 = continueAt base
  sp : (called s).reg 2#5 = frameBase s
  left : (called s).reg 11#5 = frameBase s
  right : (called s).reg 12#5 = (radixRegion base).base
  output : (called s).reg 10#5 = s.reg 10#5
  memory : (called s).mem = writeWords (frameMemory s) (frameBase s) (inputWord (digestWords (frameMemory s) (s.reg 11#5))) 4

theorem at_call {base : Addr} (c : Invocation base) : (entered c.cpu).pc = base + 346#64 := by
  change c.cpu.pc + 28#64 + 318#64 = _
  rw [c.pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem prepared {base : Addr} (c : Invocation base) : Prepared c.cpu base := by
  have step := call_effect base (entered c.cpu) (at_call c)
  have jump : called c.cpu = { (entered c.cpu).put 1#5 (continueAt base) with pc := multiplyBase base } := step
  let read := input_effect (framed c.cpu)
  have near : (execute inputLoads (framed c.cpu)).reg 2#5 = frameBase c.cpu :=
    read.stack.trans (framed_stack c.cpu)
  have dst : (execute inputLoads (framed c.cpu)).reg 10#5 = c.cpu.reg 10#5 := by
    rw [read.result]
    simp (config := {decide := true}) [framed, CPU.put, CPU.reg]
  have src : (framed c.cpu).reg 11#5 = c.cpu.reg 11#5 := by
    simp (config := {decide := true}) [framed, CPU.put, CPU.reg]
  constructor <;> rw [jump] <;>
    simp (config := {decide := true}) [entered, operands, literal, framed_stack, framed, CPU.put, CPU.reg,
      c.pc, radixRegion, riscvR2Offset, BitVec.add_assoc, near, dst, src]
  · simpa [framed, c.pc, CPU.reg] using near
  · simpa [framed, c.pc, CPU.reg] using dst

end Crypto.Kzg.FrFromDigest.RISCV64
