import Proofs.BlsG1Affine.RISCVNative

namespace Crypto.BlsG1Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.BlsFpInverse.RISCV64.Standard (serial_result)
open Crypto.Poly1305.RISCV64 (Replay Op)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)

def AbiRegs : List Reg :=
  [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def Kept (before after : CPU) : Prop := ∀ r ∈ AbiRegs, after.reg r = before.reg r

structure ChildResult {base : Addr} (c : Invocation base) (s t : CPU) (site : Site)
    (trace : List (List Access)) : Prop where
  path : Native c s trace t
  context : Context c t
  step : Step (read (layout c.cpu)) site s.mem t.mem
  outside : ∀ p, ¬(layout c.cpu).child.Contains p →
    ¬(site.output.area (layout c.cpu)).Contains p → t.mem.cells p = s.mem.cells p
  returns : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  kept : Kept s t

theorem read_agree {l : Layout} (valid : l.Valid)
    {m n : Crypto.RISCV64.Memory} {op : Operand}
    (cells : ∀ p, (op.area l).Contains p → m.cells p = n.cells p) :
    read l m op = read l n op := by
  have same : ReadSame m n (op.area l) := cells
  exact congrArg Crypto.BlsFpNeg.Words.value (same.limbs (op.valid valid) (by change 48 ≤ 48; decide))

theorem preserved_read {l : Layout} (valid : l.Valid) {s t : CPU} {a output : Operand}
    (separated : output ≠ a)
    (frame : ∀ p, ¬ l.child.Contains p → ¬(output.area l).Contains p → t.mem.cells p = s.mem.cells p) :
    read l t.mem a = read l s.mem a :=
  read_agree valid (fun p held =>
    frame p (a.outsideChild valid held) (fun write => Operand.disjoint valid separated p ⟨write, held⟩))

theorem replay_perm {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (path : Replay bytes base s ops events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | @step s _ op _ _ _ _ _ ih =>
    exact ih.trans (op.permissions s p)

theorem replay_read {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (path : Replay bytes base s ops events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction path with
  | nil => exact allowed
  | @step s _ op _ _ _ _ _ ih => exact ih ((op.memory_grants s p n).2 allowed)

private theorem wrapper_read {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpPow.RISCV64.Standard.Serial base s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact allowed
  | @step s _ op _ _ _ _ _ _ _ _ ih =>
    exact ih (Crypto.BlsFpPow.RISCV64.Standard.Op.keeps_read op s p n allowed)

private theorem power_read {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpPow.RISCV64.Standard.Native base s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | done => exact allowed
  | wrapper run _ ih => exact ih (wrapper_read run p n allowed)
  | product _ _ run _ ih => exact ih (replay_read run p n allowed)

theorem Context.after_field {base : Addr} {c : Invocation base} {s t : CPU}
    (ctx : Context c s) (samePerm : ∀ p, t.mem.perm p = s.mem.perm p)
    (keepRead : ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true)
    (outside : ∀ p, ¬(scope c.cpu).exclusive p → t.mem.cells p = s.mem.cells p) : Context c t := by
  have code (i : Image) (j : Nat) (fits : j < byteLength i.bytes + 2) :
      t.mem.cells (i.address c.cpu + BitVec.ofNat 64 j) = s.mem.cells (i.address c.cpu + BitVec.ofNat 64 j) := by
    apply outside
    intro exclusive
    exact c.separated _ exclusive (.inl ⟨i, caller_region_contains_offset (i.region c.cpu)
      (c.placement i).window.noWrap j fits⟩)
  refine ⟨⟨?_, ?_, ctx.mapped.aligned⟩, fun p => (samePerm p).trans (ctx.permissions p), ?_, ?_⟩
  · intro i j fits
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (code i j (by omega)))).trans (ctx.mapped.code i j fits)
  · intro i
    exact (canExec_cells_eq _ _ _ _ (code i)).trans (ctx.mapped.exec i)
  · intro a grant
    have keep := ctx.permission a grant
    cases a with
    | read p w =>
      simp only [Access.permitted, Bool.and_eq_true] at keep ⊢
      exact ⟨keep.1, keepRead p w.bytes keep.2⟩
    | fetch | write =>
      simpa only [Access.permitted, Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.canExec,
        allPerm_eq_of_perm samePerm] using keep
  · intro p held
    exact (outside p (fun w => c.separated p w (.inr (.inl held)))).trans (ctx.constant p held)

private theorem inverse_serial {base : Addr} {c : FpInvocation base} {events t}
    (run : Crypto.BlsFpInverse.RISCV64.Standard.Native c events t) :
    Crypto.BlsFpInverse.RISCV64.Standard.SerialResult c t ∧
      (∀ p, t.mem.perm p = c.cpu.mem.perm p) ∧
      ∀ p n, c.cpu.mem.canRead p n = true → t.mem.canRead p n = true := by
  cases run with
  | call prelude power powered tail =>
    refine ⟨serial_result powered, fun p => (replay_perm tail p).trans (powered.permission p), ?_⟩
    intro p n allowed
    apply replay_read tail p n
    apply power_read power p n
    rw [Crypto.BlsFpInverse.RISCV64.Standard.power_memory]
    exact replay_read prelude p n allowed

set_option maxHeartbeats 4000000 in
private theorem inverse_result {base : Addr} (c : Invocation base) {s t : CPU} {off : Nat} {trace}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c s) (even : off % 2 = 0)
    (canonical : reduced (read (layout c.cpu) s.mem (.input 2)))
    (path : Crypto.BlsFpInverse.RISCV64.Standard.Native (inverse_invocation c entry ctx even canonical) trace t)
    : ChildResult c s t inverseSite trace := by
  obtain ⟨result, permissions, readable⟩ := inverse_serial path
  let source := Operand.input 2
  let output := Operand.temporary 0
  let l := layout c.cpu
  have x0 := entry.argument0 source rfl
  have x1 := entry.argument1 output rfl
  have frame : ∀ p, ¬ l.child.Contains p → ¬(output.area l).Contains p →
      t.mem.cells p = s.mem.cells p := by
    intro p child out
    exact result.frame p (fun h => child (inverse_frame entry ▸ h))
      (fun h => out (inverse_output entry ▸ h))
  have unaltered (p : Addr) (offBorrow : ¬(scope c.cpu).exclusive p) : t.mem.cells p = s.mem.cells p :=
    frame p (fun h => offBorrow (.inr (child_inside c p h))) fun h => offBorrow (output_exclusive c (.temporary 0) (by decide) p h)
  have after := ctx.after_field permissions readable unaltered
  refine ⟨.inverse entry ctx even canonical path, after, ⟨?_, ?_⟩, frame, result.pc, result.stack, ?_⟩
  · have numeric := result.value
    change (readLimbs t.mem (Crypto.BlsFpInverse.RISCV64.Standard.outputArea s).base).value =
      Crypto.BlsFpInverse.RISCV64.Standard.inverseValue s at numeric
    unfold Crypto.BlsFpInverse.RISCV64.Standard.inverseValue Crypto.BlsFpInverse.RISCV64.Standard.inputValue at numeric
    rw [inverse_output entry, inverse_source entry] at numeric
    exact numeric
  · intro op apart
    exact preserved_read (valid_layout c) apart.symm frame
  · have classify : ∀ r : Reg, r ∈ AbiRegs → r = 3#5 ∨ r = 4#5 ∨
        ∃ i : Fin 13, (frameSlot i.val).register = r := by decide +kernel
    intro r member
    rcases classify r member with gp | tp | ⟨i, id⟩
    · exact path.platform r (.inl gp)
    · exact path.platform r (.inr tp)
    · rw [← id]
      exact result.saved i

private theorem paired_bases {a b : Addr} (h : a = b) (c : FpInvocation a) (d : FpInvocation b)
    (same : c.cpu.reg 2#5 = d.cpu.reg 2#5 ∧
      (Crypto.BlsFpInverse.RISCV64.Standard.inputArea c.cpu).base = (Crypto.BlsFpInverse.RISCV64.Standard.inputArea d.cpu).base ∧
      (Crypto.BlsFpInverse.RISCV64.Standard.outputArea c.cpu).base = (Crypto.BlsFpInverse.RISCV64.Standard.outputArea d.cpu).base ∧
      c.cpu.reg 1#5 = d.cpu.reg 1#5) :
    ∃ x y trace, trace.length ≤ Crypto.BlsFpInverse.RISCV64.Standard.instructionBound ∧
      Crypto.BlsFpInverse.RISCV64.Standard.Native c trace x ∧ Crypto.BlsFpInverse.RISCV64.Standard.Native d trace y := by
  cases h
  exact Crypto.BlsFpInverse.RISCV64.Standard.paired ⟨same.1, same.2.1, same.2.2.1, same.2.2.2⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem inverse_pair {base : Addr} (c d : Invocation base) {s t : CPU} {off : Nat}
    (left : Entered c.cpu s inverseSite off) (right : Entered d.cpu t inverseSite off)
    (ctxL : Context c s) (ctxR : Context d t) (even : off % 2 = 0)
    (canonL : reduced (read (layout c.cpu) s.mem (.input 2)))
    (canonR : reduced (read (layout d.cpu) t.mem (.input 2)))
    (samePc : c.cpu.pc = d.cpu.pc) (sameLayout : layout c.cpu = layout d.cpu) :
    ∃ outL outR trace, trace.length ≤ Crypto.BlsFpInverse.RISCV64.Standard.instructionBound ∧
      ChildResult c s outL inverseSite trace ∧ ChildResult d t outR inverseSite trace := by
  let invL := inverse_invocation c left ctxL even canonL
  let invR := inverse_invocation d right ctxR even canonR
  have sameBase : inverseBase c.cpu = inverseBase d.cpu := by
    unfold inverseBase
    rw [samePc]
  have work : s.reg 2#5 = t.reg 2#5 := by
    rw [left.pointers.work, right.pointers.work, sameLayout]
  have src : (Crypto.BlsFpInverse.RISCV64.Standard.inputArea s).base =
      (Crypto.BlsFpInverse.RISCV64.Standard.inputArea t).base := by
    rw [inverse_source left, inverse_source right, sameLayout]
  have dst : (Crypto.BlsFpInverse.RISCV64.Standard.outputArea s).base =
      (Crypto.BlsFpInverse.RISCV64.Standard.outputArea t).base := by
    rw [inverse_output left, inverse_output right, sameLayout]
  have link : s.reg 1#5 = t.reg 1#5 := by rw [left.link, right.link, samePc]
  obtain ⟨x, y, events, bound, replayL, replayR⟩ :=
    paired_bases sameBase invL invR ⟨work, src, dst, link⟩
  exact ⟨x, y, events, bound,
    inverse_result c left ctxL even canonL replayL,
    inverse_result d right ctxR even canonR replayR⟩

end Crypto.BlsG1Affine.RISCV64
