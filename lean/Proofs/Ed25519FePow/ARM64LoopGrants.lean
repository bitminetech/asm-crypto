import Proofs.Ed25519FePow.ARM64LoopGeometry
import Proofs.Ed25519FePow.ExponentWords

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (canRead_write8 canRead_write32 permittedInstruction caller_outside_delta
  caller_region_contains_offset caller_region_read allPerm_true_iff runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (extraScalar localInstruction)
open Crypto.X25519.Mul.ARM64 (scratch)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private theorem canRead_writeSized (width : Arm64.MemWidth) (m : Arm64.Memory)
    (dst val addr : Word) (bytes : Nat) (ready : m.canRead addr bytes = true) :
    (m.writeSized width dst val).canRead addr bytes = true := by
  cases width
  · exact canRead_write8 _ _ _ _ _ ready
  · unfold Arm64.Memory.writeSized Arm64.Memory.write16
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ ready)
  · exact canRead_write32 _ _ _ _ _ ready
  · simp only [Arm64.Memory.writeSized]
    repeat' apply canRead_write8
    exact ready

private theorem str_readable (s : Arm64.State) (width : Arm64.MemWidth) (src : Arm64.Reg)
    (mode : Arm64.AddrMode) (p : Word) (bytes : Nat) (ready : s.mem.canRead p bytes = true) :
    (execute (.str width src mode) s).mem.canRead p bytes = true := by
  simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
  repeat' split
  all_goals first | exact ready | exact canRead_writeSized _ _ _ _ _ _ ready

private theorem stp_readable (s : Arm64.State) (width : Arm64.Width) (src1 src2 : Arm64.Reg)
    (mode : Arm64.AddrMode) (p : Word) (bytes : Nat) (ready : s.mem.canRead p bytes = true) :
    (execute (.stp width src1 src2 mode) s).mem.canRead p bytes = true := by
  simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
  repeat' split
  all_goals first
    | exact ready
    | exact canRead_writeSized .W32 _ _ _ _ _ (canRead_writeSized .W32 _ _ _ _ _ ready)
    | exact canRead_writeSized .X64 _ _ _ _ _ (canRead_writeSized .X64 _ _ _ _ _ ready)

set_option maxHeartbeats 5000000 in
private theorem local_readable (i : Arm64.Instr) (s : Arm64.State) (p : Word) (bytes : Nat)
    (form : localInstruction i = true) (ready : s.mem.canRead p bytes = true) :
    (execute i s).mem.canRead p bytes = true := by
  cases i <;> simp only [localInstruction, permittedInstruction, extraScalar, Bool.or_false,
    Bool.false_or, Bool.false_eq_true] at form
  case str width src mode => exact str_readable s width src mode p bytes ready
  case stp width src1 src2 mode => exact stp_readable s width src1 src2 mode p bytes ready
  all_goals
    simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm,
      Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift,
      Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execLdr, Arm64.execLdp, Arm64.execAddSubCarry,
      Arm64.execDataProc3, Arm64.execCondSelect]
    repeat' split
    all_goals exact ready

private theorem operation_readable {op : Instr} (allowed : Crypto.ARM64.Linked.Operation op)
    (s : State) (p : Word) (n : Nat) (ready : s.mem.canRead p n = true) :
    (execute op s).mem.canRead p n = true := by
  cases allowed with
  | localStep forms => exact local_readable _ s p n forms ready
  | call displacement => exact ready
  | pure effect => simpa only [effect.keepsMemory] using ready

theorem Path.readable {base : Word} {s t : State} (path : Path base s t)
    (p : Word) (n : Nat) (ready : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  obtain ⟨_, run⟩ := path
  induction run with
  | nil => exact ready
  | step allowed _ _ _ _ ih => exact ih (operation_readable allowed _ p n ready)

theorem Path.writable {base : Word} {s t : State} (path : Path base s t)
    (p : Word) (n : Nat) (ready : s.mem.canWrite p n = true) :
    t.mem.canWrite p n = true := by
  obtain ⟨_, run⟩ := path
  unfold Memory.canWrite at ready ⊢
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i fits
  rw [run.keeps_permissions]
  exact (allPerm_true_iff _ _ _ _).mp ready i fits

theorem RoundStack.transport {base : Word} {c : Call base} {s t : State}
    (grants : RoundStack c s) (path : Path base s t) (position : t.sp = s.sp) : RoundStack c t :=
  ⟨position.trans grants.position, by unfold State.spAligned; rw [position]; exact grants.aligned,
    fun p inside => path.readable p 1 (grants.read p inside),
    fun p inside => path.writable p 1 (grants.write p inside)⟩

private theorem after_probe_stack (s : State) (grants : MulGrants true s) : (afterProbe s).sp = s.sp :=
  (probe_stack _).trans (mulOutput_exact grants).2.1

structure ExponentTable (state : State) (address : Word) (e : Nat) : Prop where
  read : ∀ i : Fin 4, state.mem.canRead (address + BitVec.ofNat 64 (8 * i.val)) 8 = true
  word : ∀ i : Fin 4, state.mem.read64 (address + BitVec.ofNat 64 (8 * i.val)) = exponentWord e i.val

private theorem exponent_table_after {base : Word} {s t : State} {p : Word} {e : Nat}
    (table : ExponentTable s p e) (path : Path base s t)
    (keeps : ∀ i : Fin 32, t.mem.cells (p + BitVec.ofNat 64 i.val) = s.mem.cells (p + BitVec.ofNat 64 i.val)) :
    ExponentTable t p e := by
  refine ⟨fun i => path.readable _ 8 (table.read i), ?_⟩
  intro i
  refine (read64_eq_of_cells _ (fun j => ?_)).trans (table.word i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact keeps ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

private theorem stack_offset {base : Word} {c : Call base} {s : State} (grants : RoundStack c s) :
    s.sp = (stackArea c.cpu).base + 64#64 := by
  rw [grants.position]
  change c.cpu.sp - 192#64 = c.cpu.sp - 256#64 + 64#64
  bv_omega

private theorem outside_offset {base : Word} {c : Call base} {s : State} {p : Word}
    (grants : RoundStack c s) (outside : ¬(stackArea c.cpu).Contains p)
    (offset size : Nat) (fits : 64 + offset + size ≤ 256) :
    size ≤ (p - (s.sp + BitVec.ofNat 64 offset)).toNat := by
  rw [stack_offset grants, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact outside_slice c p outside (64 + offset) size fits

private theorem outside_scratch {base : Word} {c : Call base} {s : State} {p : Word}
    (grants : RoundStack c s) (outside : ¬(stackArea c.cpu).Contains p) :
    64 ≤ (p - scratch s).toNat := by
  change 64 ≤ (p - (s.sp - 64#64)).toNat
  rw [stack_offset grants, BitVec.add_sub_cancel]
  have d := caller_outside_delta _ c.stack_valid p outside
  change 256 ≤ _ at d
  omega

theorem mulOutput_keeps_outside {base : Word} {c : Call base} {s : State} {p : Word}
    (stack : RoundStack c s) (square : Bool) (outside : ¬(stackArea c.cpu).Contains p) :
    (mulOutput square s).mem.cells p = s.mem.cells p := by
  apply mulOutput_outside (stack.mulGrants square) p
  · cases square
    · exact outside_offset stack outside 32 32 (by decide)
    · exact outside_offset stack outside 64 32 (by decide)
  · exact outside_scratch stack outside

structure RoundSetup {base : Word} (c : Call base) (s : State) (i : Fin 255) (e : Nat) : Prop where
  stack : RoundStack c s
  site : s.pc = base + 72#64
  live : s.status = .Running
  text : (powerProgram base).CodeLoaded s.mem
  child : (imageAt base .multiplier).CodeLoaded s.mem
  counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val
  pointer : s.readReg64 .x21 = (exponentArea c.cpu).base
  table : ExponentTable s (exponentArea c.cpu).base e

theorem round_ready {base : Word} {c : Call base} {s : State} {i : Fin 255} {e : Nat}
    (start : RoundSetup c s i e) : RoundValues base s i e ∧ RoundStack c (afterProbe s) := by
  have square := start.stack.mulGrants true
  obtain ⟨path, exit⟩ := child_path true base s start.site start.live start.text start.child square
  have site : (mulOutput true s).pc = base + 88#64 := exit
  have kept (k : Fin 32) :
      (mulOutput true s).mem.cells ((exponentArea c.cpu).base + BitVec.ofNat 64 k.val) =
        s.mem.cells ((exponentArea c.cpu).base + BitVec.ofNat 64 k.val) := by
    apply mulOutput_keeps_outside start.stack true
    have within := caller_region_contains_offset _ c.exponentValid k.val k.isLt
    exact fun hit => c.stackExponent _ ⟨hit, within⟩
  have words := exponent_table_after start.table path kept
  have ptr : (mulOutput true s).readReg64 .x21 = (exponentArea c.cpu).base :=
    (mulOutput_keeps_saved true s 2).trans start.pointer
  let word : Fin 4 := ⟨i.val / 64, by have := i.isLt; omega⟩
  have indexSite : exponentAddress (mulOutput true s) i =
      (exponentArea c.cpu).base + BitVec.ofNat 64 (8 * word.val) := by
    change (mulOutput true s).readReg64 .x21 + _ = _
    rw [ptr]
    rfl
  have bit : ProbeInput i e (mulOutput true s) := by
    refine ⟨(mulOutput_keeps_saved true s 1).trans start.counter, ?_, ?_⟩
    · rw [indexSite]
      exact words.read word
    · rw [indexSite]
      exact words.word word
  have probe := probe_path (powerProbe_replays base _ i e bit site (path.code start.text) path.running)
  have stack := start.stack.transport (path.trans probe) (after_probe_stack s square)
  exact ⟨⟨square, site, bit, fun _ => stack.mulGrants false, fun _ => stack.copyGrants⟩, stack⟩

private theorem round_keeps_cells {base : Word} {c : Call base} {s : State} {i : Fin 255} {e : Nat}
    (start : RoundSetup c s i e) (p : Word)
    (acc : 32 ≤ (p - (s.sp + 32#64)).toNat)
    (temp : 32 ≤ (p - (s.sp + 64#64)).toNat)
    (work : 64 ≤ (p - scratch s).toNat) :
    (round base s).mem.cells p = s.mem.cells p := by
  obtain ⟨ready, _⟩ := round_ready start
  have square := mulOutput_outside ready.square p temp work
  have sp := after_probe_stack s ready.square
  have probe : (afterProbe s).mem.cells p = s.mem.cells p := by
    have mem : (afterProbe s).mem = (mulOutput true s).mem := (power_chosen _ i e ready.bit).2
    rw [mem]
    exact square
  have site : (afterProbe s).pc = base + (if e.testBit i.val then 104#64 else 124#64) := by
    rw [show (afterProbe s).pc = _ from (power_chosen _ i e ready.bit).1, ready.squareReturn]
    cases e.testBit i.val <;> simp [BitVec.add_assoc]
  change (runDecoded powerLatch (joined base s)).mem.cells p = _
  rw [(latch_frame _).1]
  cases bit : e.testBit i.val
  · rw [bit] at site
    have skip : (afterProbe s).pc ≠ base + 104#64 := by rw [site]; simp
    rw [joined, if_neg skip]
    exact (squareCopy_outside _ (ready.copy bit) p (by rw [sp]; exact acc)).trans probe
  · rw [bit] at site
    have hit : (afterProbe s).pc = base + 104#64 := site
    rw [joined, if_pos hit]
    apply Eq.trans (mulOutput_outside (ready.product bit) p ?_ ?_) probe
    · change 32 ≤ (p - ((afterProbe s).sp + 32#64)).toNat
      rwa [sp]
    · change 64 ≤ (p - ((afterProbe s).sp - 64#64)).toNat
      rw [sp]
      exact work

theorem round_keeps_outside {base : Word} {c : Call base} {s : State} {i : Fin 255} {e : Nat}
    (start : RoundSetup c s i e) (p : Word) (outside : ¬(stackArea c.cpu).Contains p) :
    (round base s).mem.cells p = s.mem.cells p :=
  round_keeps_cells start p (outside_offset start.stack outside 32 32 (by decide))
    (outside_offset start.stack outside 64 32 (by decide)) (outside_scratch start.stack outside)

theorem round_keeps_frame {base : Word} {c : Call base} {s : State} {i : Fin 255} {e : Nat}
    (start : RoundSetup c s i e) (j : Fin 96) :
    let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 j.val
    (round base s).mem.cells p = s.mem.cells p := by
  have atFrame : c.cpu.sp - 96#64 = s.sp + 96#64 := by rw [start.stack.position]; bv_omega
  dsimp only
  rw [atFrame]
  apply round_keeps_cells start
  · have delta (x o : Word) : x + 96#64 + o - (x + 32#64) = 64#64 + o := by bv_omega
    rw [delta]
    exact (show ∀ k : Fin 96, 32 ≤ (64#64 + BitVec.ofNat 64 k.val).toNat from by decide +kernel) j
  · have delta (x o : Word) : x + 96#64 + o - (x + 64#64) = 32#64 + o := by bv_omega
    rw [delta]
    exact (show ∀ k : Fin 96, 32 ≤ (32#64 + BitVec.ofNat 64 k.val).toNat from by decide +kernel) j
  · have delta (x o : Word) : x + 96#64 + o - (x - 64#64) = 160#64 + o := by bv_omega
    change 64 ≤ (s.sp + 96#64 + _ - (s.sp - 64#64)).toNat
    rw [delta]
    exact (show ∀ k : Fin 96, 64 ≤ (160#64 + BitVec.ofNat 64 k.val).toNat from by decide +kernel) j

structure RoundResult {base : Word} (c : Call base) (s : State) (i : Fin 255) (e : Nat) : Prop where
  path : Path base s (round base s)
  stack : RoundStack c (round base s)
  site : (round base s).pc = base + (if 0 < i.val then 72#64 else 148#64)
  counter : (round base s).readReg64 .x20 = BitVec.ofNat 64 i.val - 1#64
  pointer : (round base s).readReg64 .x21 = (exponentArea c.cpu).base
  target : (round base s).readReg64 .x19 = s.readReg64 .x19
  table : ExponentTable (round base s) (exponentArea c.cpu).base e

theorem round_result {base : Word} {c : Call base} {s : State} {i : Fin 255} {e : Nat}
    (start : RoundSetup c s i e) : RoundResult c s i e := by
  obtain ⟨ready, _⟩ := round_ready start
  have path := round_path ready start.site start.live start.text start.child
  obtain ⟨site, index, sp, ptr, out⟩ :=
    round_control ready start.counter start.site start.live start.text start.child
  have table := exponent_table_after start.table path (fun k =>
    round_keeps_outside start _ (fun hit =>
      c.stackExponent _ ⟨hit, caller_region_contains_offset _ c.exponentValid k.val k.isLt⟩))
  exact ⟨path, start.stack.transport path sp, site, index, ptr.trans start.pointer, out, table⟩

private theorem cursor_decrement (n : Nat) (more : n < 254) :
    BitVec.ofNat 64 (254 - n) - 1#64 = BitVec.ofNat 64 (254 - (n + 1)) := by
  have shape : 254 - n = (254 - (n + 1)) + 1 := by omega
  rw [show (254 - n : Nat) = _ from shape, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem loop_setup {base : Word} {c : Call base} {s : State} {e : Nat}
    (init : RoundSetup c s 254 e) (n : Nat) (bound : n < 255) :
    RoundSetup c (iterate base s n) ⟨254 - n, by omega⟩ e := by
  induction n with
  | zero => exact init
  | succ n ih =>
    have prior := ih (by omega)
    have pass := round_result prior
    change RoundSetup c (round base (iterate base s n)) _ e
    have more : 0 < 254 - n := by omega
    have position : (round base (iterate base s n)).pc = base + 72#64 := by
      simpa only [Fin.val_mk, if_pos more] using pass.site
    have next : (round base (iterate base s n)).readReg64 .x20 = BitVec.ofNat 64 (254 - (n + 1)) :=
      pass.counter.trans (cursor_decrement n (by omega))
    exact ⟨pass.stack, position, pass.path.running, pass.path.code prior.text,
      pass.path.code prior.child, next, pass.pointer, pass.table⟩

theorem loop_complete {base : Word} {c : Call base} {s : State} {e : Nat}
    (init : RoundSetup c s 254 e) : BoundedPath base s (iterate base s 255) (319 * 255) ∧
      (iterate base s 255).pc = base + 148#64 ∧ RoundStack c (iterate base s 255) := by
  have path := iterate_bounded base s e init.live init.text init.child
    (fun n bound => (loop_setup init n bound).site)
    (fun n bound => (round_ready (loop_setup init n bound)).1) 255 (by decide)
  have last := round_result (loop_setup init 254 (by decide))
  exact ⟨path, last.site, last.stack⟩

open EthLib.Base.ByteOrder (ofLE)

def exponent (s : State) := fieldAt s (exponentArea s).base

theorem entry_round_setup {base : Word} (c : Call base) (entry : EntryRun c) :
    RoundSetup c (seeded c.cpu) 254 (ofLE (exponent c.cpu)) := by
  have spAligned : (seeded c.cpu).spAligned = true := by
    change ((seeded c.cpu).sp &&& 15#64 == 0#64) = true
    rw [entry.stack]
    apply beq_iff_eq.mpr
    have fits : 256 ≤ c.cpu.sp.toNat := c.stackFits
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 192 (by omega) (by decide)
      (beq_iff_eq.mp c.stackAligned)
  have stack : RoundStack c (seeded c.cpu) :=
    ⟨entry.stack, spAligned, fun p inside => entry.path.readable _ _ (c.stackRead p inside),
      fun p inside => entry.path.writable _ _ (c.stackWrite p inside)⟩
  have initialTable : ExponentTable c.cpu (exponentArea c.cpu).base (ofLE (exponent c.cpu)) := by
    refine ⟨?_, ?_⟩
    · intro i
      apply caller_region_read _ _ c.exponentValid c.exponentRead _ _
      have bound := i.isLt
      change 8 * i.val + 8 ≤ 32
      omega
    · intro i
      have eq := exponent_word_eq
        (Crypto.X25519.Add.ARM64.readWords c.cpu.mem (exponentArea c.cpu).base) i
      have small : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
      rw [exponent, fieldAt, eq]
      rcases small i with rfl | rfl | rfl | rfl <;> first | rfl | simp [exponentLimb, Crypto.X25519.Add.ARM64.readWords]
  have table := exponent_table_after initialTable entry.path (fun k =>
    entry.outside _ (fun hit =>
      c.stackExponent _ ⟨hit, caller_region_contains_offset _ c.exponentValid k.val k.isLt⟩))
  exact ⟨stack, entry.instruction, entry.path.running, entry.path.code c.wrapper,
    entry.path.code c.multiplier, entry.cursor, entry.table, table⟩

private theorem iterate_keeps_target {base : Word} {c : Call base} {s : State} {e : Nat}
    (init : RoundSetup c s 254 e) (n : Nat) (bound : n ≤ 255) :
    (iterate base s n).readReg64 .x19 = s.readReg64 .x19 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (round_result (loop_setup init n (by omega))).target.trans (ih (by omega))

private theorem iterate_keeps_outside {base : Word} {c : Call base} {s : State} {e : Nat}
    (init : RoundSetup c s 254 e) (p : Word) (outside : ¬(stackArea c.cpu).Contains p)
    (n : Nat) (bound : n ≤ 255) :
    (iterate base s n).mem.cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih => exact (round_keeps_outside (loop_setup init n (by omega)) p outside).trans (ih (by omega))

def finished {base : Word} (c : Call base) := iterate base (seeded c.cpu) 255

private theorem iterate_keeps_frame {base : Word} {c : Call base} {s : State} {e : Nat}
    (init : RoundSetup c s 254 e) (j : Fin 96) (n : Nat) (bound : n ≤ 255) :
    let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 j.val
    (iterate base s n).mem.cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih => exact (round_keeps_frame (loop_setup init n (by omega)) j).trans (ih (by omega))

structure BodyRun {base : Word} (c : Call base) (state : State) : Prop where
  bounded : BoundedPath base c.cpu state (18 + 319 * 255)
  instruction : state.pc = base + 148#64
  stack : RoundStack c state
  target : state.readReg64 .x19 = (outputArea c.cpu).base
  exactAccumulator : accumulator state = foldedReference (fieldAt c.cpu (inputArea c.cpu).base) (exponent c.cpu)
  result : RepresentsPower (fieldAt c.cpu (inputArea c.cpu).base) (exponent c.cpu) (accumulator state)
  outside : ∀ p, ¬(stackArea c.cpu).Contains p → state.mem.cells p = c.cpu.mem.cells p
  frame : ∀ j : Fin 96, let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 j.val
    state.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p

theorem BodyRun.path {base : Word} {c : Call base} {state : State} (body : BodyRun c state) :
    Path base c.cpu state := body.bounded.path

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem body_run {base : Word} (c : Call base) : BodyRun c (finished c) := by
  have entry := enter_fresh c
  have initial := entry_round_setup c entry
  obtain ⟨path, site, stack⟩ := loop_complete initial
  have target := (iterate_keeps_target initial 255 (by decide)).trans entry.target
  have result := iterate_rfc base (seeded c.cpu) (exponent c.cpu) c.exponentFits entry.accumulator
    (fun n bound => (round_ready (loop_setup initial n bound)).1)
  rw [entry.data] at result
  exact ⟨entry.bounded.trans path, site, stack, target, result.1, result.2,
    fun p outside => (iterate_keeps_outside initial p outside 255 (by decide)).trans (entry.outside p outside),
    fun j => (iterate_keeps_frame initial j 255 (by decide)).trans (entry.frame j)⟩

end Crypto.Ed25519.FePow.ARM64
