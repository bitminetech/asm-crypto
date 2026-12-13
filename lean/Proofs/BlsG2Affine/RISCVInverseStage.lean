import Proofs.BlsG2Affine.RISCVNative

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)

private theorem replay_read {bytes address ops s t events}
    (run : Crypto.Poly1305.RISCV64.Replay bytes address s ops events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact allowed
  | @step cpu _ op _ _ _ _ _ ih => exact ih ((op.memory_grants cpu p n).2 allowed)

private theorem power_read {base : Addr} {s t : CPU} {events}
    (run : Crypto.BlsFpPow.RISCV64.Standard.Native base s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | done => exact allowed
  | wrapper path _ ih => exact ih (path.keeps_read p n allowed)
  | product _ _ path _ ih => exact ih (replay_read path p n allowed)

private theorem inverse_perm {base : Addr} {c : Crypto.BlsFpInverse.RISCV64.Standard.Invocation base}
    {events out} (run : Crypto.BlsFpInverse.RISCV64.Standard.Native c events out) (p : Addr) :
    out.mem.perm p = c.cpu.mem.perm p := by
  cases run with
  | call _ _ powered tail =>
    exact (Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm tail p).trans (powered.permission p)

private theorem jump_mem (s : CPU) (link target : Addr) :
    ({s.put 1 link with pc := target} : CPU).mem = s.mem := rfl

private theorem power_mem (s : CPU) :
    (Crypto.BlsFpInverse.RISCV64.Standard.powerEntry s).mem =
      (Crypto.BlsFpInverse.RISCV64.Standard.entered s).mem := by
  unfold Crypto.BlsFpInverse.RISCV64.Standard.powerEntry
  exact jump_mem _ _ _

attribute [local irreducible] Crypto.BlsFpInverse.RISCV64.Standard.powerEntry
  Crypto.BlsFpInverse.RISCV64.Standard.entered Crypto.BlsFpInverse.RISCV64.Standard.finished

set_option maxHeartbeats 2500000 in
private theorem inverse_access {base : Addr} {c : Crypto.BlsFpInverse.RISCV64.Standard.Invocation base}
    {events out} (run : Crypto.BlsFpInverse.RISCV64.Standard.Native c events out) (a : Access)
    (grant : a.permitted c.cpu.mem = true) : a.permitted out.mem = true := by
  have perms := inverse_perm run
  open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm) in
  cases a with
  | fetch p n =>
    simpa only [Access.permitted, Arm64.Memory.canExec, allPerm_eq_of_perm perms] using grant
  | write p n =>
    simpa only [Access.permitted, Crypto.BlsFpPow.RISCV64.Standard.mem_write_stable perms] using grant
  | read p n =>
    simp only [Access.permitted, Bool.and_eq_true] at grant ⊢
    refine ⟨grant.1, ?_⟩
    cases run with
    | call prelude power _ tail =>
      have front := replay_read prelude p n.bytes grant.2
      have start : (Crypto.BlsFpInverse.RISCV64.Standard.powerEntry c.cpu).mem.canRead p n.bytes = true := by
        rw [power_mem]
        exact front
      exact replay_read tail p n.bytes (power_read power p n.bytes start)

private theorem quadratic_permissions {base : Addr} {c : Crypto.BlsFp2Inverse.RISCV64.Invocation base}
    {s t : CPU} {events : List (List Access)}
    (path : Crypto.BlsFp2Inverse.RISCV64.Native c s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | empty => rfl
  | segment _ _ replay => exact Crypto.BlsFp2Inverse.RISCV64.segment_permissions replay p
  | inverse _ _ native => exact inverse_perm native p
  | append _ _ first last => exact last.trans first

private theorem quadratic_access {base : Addr} {c : Crypto.BlsFp2Inverse.RISCV64.Invocation base}
    {s t : CPU} {events : List (List Access)}
    (path : Crypto.BlsFp2Inverse.RISCV64.Native c s events t) (a : Access)
    (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | empty => exact grant
  | segment _ _ replay => exact Crypto.BlsFp2Inverse.RISCV64.permitted_after replay a grant
  | inverse _ _ native => exact inverse_access native a grant
  | append _ _ first last => exact last (first grant)

def AbiRegs : List Reg :=
  [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def Kept (before after : CPU) : Prop := ∀ r ∈ AbiRegs, after.reg r = before.reg r

structure ChildResult {base : Addr} (c : Invocation base) (s t : CPU) (site : Site)
    (trace : List (List Access)) : Prop where
  path : Native c s trace t
  context : Context c t
  step : Step (read (layout c.cpu)) site s.mem t.mem
  outside : ∀ p, ¬(layout c.cpu).child.Contains p →
    ¬(site.output.area (layout c.cpu)).Contains p →
    ¬(site.destination.area (layout c.cpu)).Contains p → t.mem.cells p = s.mem.cells p
  returns : t.pc = s.reg 1#5 + BitVec.ofNat 64 (afterBytes site)
  stack : t.reg 2#5 = s.reg 2#5
  kept : Kept s t

theorem preserved_read {l : Layout} (valid : l.Valid) {s t : CPU} {a output : Operand}
    (separated : output ≠ a)
    (frame : ∀ p, ¬ l.child.Contains p → ¬(output.area l).Contains p → t.mem.cells p = s.mem.cells p) :
    read l t.mem a = read l s.mem a := by
  have same : ReadSame t.mem s.mem (a.area l) := by
    intro p held
    exact frame p (a.outsideChild valid held) (fun write => Operand.disjoint valid separated p ⟨write, held⟩)
  let upper := Crypto.BlsFp12Conjugate.slice (a.area l) 48 48
  have validUpper : upper.Valid := Crypto.BlsFp12Conjugate.slice_valid _ _ _ (a.valid valid)
    (by change 48 + 48 ≤ 96; decide) (by decide)
  have high : ReadSame t.mem s.mem upper := fun p member =>
    same p (Crypto.BlsFp12Conjugate.slice_inside _ _ _ (a.valid valid)
      (by change 48 + 48 ≤ 96; decide) (by decide) p member)
  have lowerWords : readLimbs t.mem (a.address l) = readLimbs s.mem (a.address l) :=
    same.limbs (a.valid valid) (by change 48 ≤ 96; decide)
  have upperWords : readLimbs t.mem (a.address l + 48#64) = readLimbs s.mem (a.address l + 48#64) :=
    high.limbs validUpper (by change 48 ≤ 48; decide)
  rw [read, read, lowerWords, upperWords]

set_option maxHeartbeats 4000000 in
private theorem inverse_result {base : Addr} (c : Invocation base) {s t : CPU} {off : Nat} {trace}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c s) (even : off % 2 = 0)
    (canonical : reduced (read (layout c.cpu) s.mem (.input 2)))
    (path : Crypto.BlsFp2Inverse.RISCV64.Native (inverse_invocation c entry ctx even canonical) s trace t)
    (result : Crypto.BlsFp2Inverse.RISCV64.SerialResult (inverse_invocation c entry ctx even canonical) t) :
    ChildResult c s t inverseSite trace := by
  let source := Operand.input 2
  let output := Operand.temporary 0
  let l := layout c.cpu
  have x0 := entry.argument0 source rfl
  have x1 := entry.argument1 output rfl
  have frame : ∀ p, ¬ l.child.Contains p → ¬(output.area l).Contains p →
      t.mem.cells p = s.mem.cells p := by
    intro p child out
    have childShape : Crypto.BlsFp2Inverse.RISCV64.frame s = l.child := by
      rw [child_stack]
      change (⟨s.reg 2#5 - 1248#64, 1248⟩ : Region) = _
      rw [entry.pointers.work]
    apply result.frame p (childShape.symm ▸ child)
    change ¬(⟨s.reg 11#5, 96⟩ : Region).Contains p
    rw [x1]
    exact out
  have unaltered (p : Addr) (offBorrow : ¬(scope c.cpu).exclusive p) : t.mem.cells p = s.mem.cells p :=
    frame p (fun h => offBorrow (.inr (child_inside c p h))) fun h => offBorrow (output_exclusive c (.temporary 0) (by decide) p h)
  have code (i : Image) (j : Nat) (fits : j < byteLength i.bytes + 2) :
      t.mem.cells (i.address c.cpu + BitVec.ofNat 64 j) = s.mem.cells (i.address c.cpu + BitVec.ofNat 64 j) := by
    apply unaltered
    intro exclusive
    exact c.separated _ exclusive (.inl ⟨i, caller_region_contains_offset (i.region c.cpu)
      (c.placement i).window.noWrap j fits⟩)
  have after : Context c t := by
    refine ⟨⟨?_, ?_, ctx.mapped.aligned⟩,
      fun p => (quadratic_permissions path p).trans (ctx.permissions p),
      fun a grant => quadratic_access path a (ctx.permission a grant), ?_⟩
    · intro i j fits
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (code i j (by omega)))).trans (ctx.mapped.code i j fits)
    · intro i
      exact (canExec_cells_eq _ _ _ _ (code i)).trans (ctx.mapped.exec i)
    · intro p held
      exact (unaltered p (fun w => c.separated p w (.inr (.inl held)))).trans (ctx.constant p held)
  have value : read l t.mem output = inverseSite.operation.evaluate (read l s.mem) := by
    have numeric := result.value
    change
      (Crypto.BlsFp2Inverse.RISCV64.coefficients t.mem (s.reg 11#5)).values =
      Crypto.BlsFp2Inverse.reference
        (Crypto.BlsFp2Inverse.RISCV64.coefficients s.mem (s.reg 10#5)).bytes at numeric
    rw [x0, x1] at numeric
    let a := Crypto.BlsFp2Inverse.RISCV64.coefficients s.mem (source.address l)
    change (Crypto.BlsFp2Inverse.RISCV64.coefficients t.mem (output.address l)).values = invert a.values
    rw [show invert a.values = Crypto.BlsFp2Inverse.reference a.bytes from Crypto.BlsFp6Inverse.invert_agrees a canonical]
    exact numeric
  refine ⟨.inverse entry ctx even canonical path, after, ⟨value, value, ?_⟩, (fun p nc no _ => frame p nc no),
    (by simpa only [show afterBytes inverseSite = 0 by rfl, (show BitVec.ofNat 64 0 = 0#64 from rfl), BitVec.add_zero] using result.returns), result.stack, result.kept⟩
  intro op apart _
  exact preserved_read (valid_layout c) apart.symm frame

private theorem paired_bases {a b : Addr} (h : a = b)
    (c : Crypto.BlsFp2Inverse.RISCV64.Invocation a)
    (d : Crypto.BlsFp2Inverse.RISCV64.Invocation b)
    (same : Crypto.BlsFp2Inverse.RISCV64.Public c.cpu d.cpu) :
    ∃ x y trace, trace.length ≤ Crypto.BlsFp2Inverse.RISCV64.instructionBound ∧
      Crypto.BlsFp2Inverse.RISCV64.Native c c.cpu trace x ∧
      Crypto.BlsFp2Inverse.RISCV64.Native d d.cpu trace y ∧
      Crypto.BlsFp2Inverse.RISCV64.SerialResult c x ∧
      Crypto.BlsFp2Inverse.RISCV64.SerialResult d y := by
  cases h
  exact Crypto.BlsFp2Inverse.RISCV64.paired c d same

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem inverse_pair {base : Addr} (c d : Invocation base) {s t : CPU} {off : Nat}
    (left : Entered c.cpu s inverseSite off) (right : Entered d.cpu t inverseSite off)
    (ctxL : Context c s) (ctxR : Context d t) (even : off % 2 = 0)
    (canonL : reduced (read (layout c.cpu) s.mem (.input 2)))
    (canonR : reduced (read (layout d.cpu) t.mem (.input 2)))
    (samePc : c.cpu.pc = d.cpu.pc) (sameLayout : layout c.cpu = layout d.cpu) :
    ∃ outL outR trace, trace.length ≤ Crypto.BlsFp2Inverse.RISCV64.instructionBound ∧
      ChildResult c s outL inverseSite trace ∧ ChildResult d t outR inverseSite trace := by
  let invL := inverse_invocation c left ctxL even canonL
  let invR := inverse_invocation d right ctxR even canonR
  have sameBase : inverseBase c.cpu = inverseBase d.cpu := by
    unfold inverseBase anchor
    rw [samePc]
  have same : Crypto.BlsFp2Inverse.RISCV64.Public s t := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact left.pc.trans (sameBase.trans right.pc.symm)
    · rw [left.pointers.work, right.pointers.work, sameLayout]
    · rw [left.argument0 (.input 2) rfl, right.argument0 (.input 2) rfl, sameLayout]
    · rw [left.argument1 (.temporary 0) rfl, right.argument1 (.temporary 0) rfl, sameLayout]
    · rw [left.link, right.link, samePc]
  obtain ⟨x, y, events, bound, replayL, replayR, resultL, resultR⟩ :=
    paired_bases sameBase invL invR same
  exact ⟨x, y, events, bound,
    inverse_result c left ctxL even canonL replayL resultL,
    inverse_result d right ctxR even canonR replayR resultR⟩

end Crypto.BlsG2Affine.RISCV64
