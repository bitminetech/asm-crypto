import Proofs.AES128GCMAD.RISCVInitialCode
import Proofs.AES128GCMAD.RISCVPathResources

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack wrapperSavedMemory)
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access Width)
open Crypto.AES128CTR.RISCV64 (Op DataGrants data_grants_append observations runDecoded run_append region_access_write region_access_read)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read allPerm_true_iff)

set_option maxRecDepth 9500 in
private theorem cleared_data (s : CPU) (indices : List Nat)
    (rights : ∀ i ∈ indices, (Access.write (s.reg 5#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants (indices.map fun i => scalar (.store .double 0 5 (BitVec.ofNat 64 (8 * i))) 4) s := by
  induction indices generalizing s with
  | nil => trivial
  | cons i tail ih =>
    let op := scalar (.store .double 0 5 (BitVec.ofNat 64 (8 * i))) 4
    have place : (op.step s).reg 5#5 = s.reg 5#5 := rfl
    have available : (op.accesses s).drop 1 = [.write (s.reg 5#5 + BitVec.ofNat 64 (8 * i)) .double] := rfl
    have first : ((op.accesses s).drop 1).all (Access.permitted s.mem) = true := by
      simpa only [available, List.all_cons, List.all_nil, Bool.and_true] using rights i List.mem_cons_self
    exact ⟨first, ih (op.step s) (by
      intro j member
      rw [place]
      exact op.permitted_after s _ (rights j (List.mem_cons_of_mem _ member)))⟩

set_option maxRecDepth 9500 in
theorem workspace_store {base : Addr} (call : Invocation base) {s : CPU} {events : List (List Access)}
    (path : NativePath call call.cpu events s) (off : Nat) (width : Width)
    (fit : off + width.bytes ≤ 816) (aligned : off % width.bytes = 0) :
    (Access.write (wrapperStack call.cpu + BitVec.ofNat 64 off) width).permitted s.mem = true := by
  let area := regionSlice (callStack call.cpu) 672 816
  have geom := stack_slot call 672 816 (by decide)
  have areaBase : area.base = wrapperStack call.cpu := (workspace_address call.cpu).symm
  have align : area.base.toNat % width.bytes = 0 := by
    have ws := workspace_aligned call
    rw [areaBase]
    cases width <;> simp only [Width.bytes] <;> omega
  rw [← areaBase]
  apply region_access_write s area geom.1
    (fun p hit => path.keeps_write p (call.stackAccess.writes p (geom.2 p hit))) off width fit align aligned

set_option maxRecDepth 9500 in
private theorem clear_grants {base : Addr} (call : Invocation base) {s : CPU} {events : List (List Access)}
    (path : NativePath call call.cpu events s) (sp : s.reg 2#5 = wrapperStack call.cpu) : DataGrants clearInitial s := by
  let add := scalar (.addi 5 2 704) 4
  change true = true ∧ DataGrants _ (add.step s)
  refine ⟨rfl, cleared_data _ _ ?_⟩
  intro i hi
  have bound := List.mem_range.mp hi
  have location : (add.step s).reg 5#5 = wrapperStack call.cpu + 704#64 := by
    change ((s.advance 4).put 5#5 (s.reg 2#5 + 704#64)).reg 5#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl, sp]
  rw [location, BitVec.add_assoc, ← show BitVec.ofNat 64 704 = 704#64 from rfl, ← BitVec.ofNat_add]
  exact add.permitted_after s _ (workspace_store call path (704 + 8 * i) .double
    (by change 704 + 8 * i + 8 ≤ 816; omega) (by change (704 + 8 * i) % 8 = 0; omega))

private theorem iv_load {base : Addr} (call : Invocation base) {s : CPU} {events : List (List Access)}
    (path : NativePath call call.cpu events s) (pointer : s.reg 18#5 = call.cpu.reg 11#5) : DataGrants loadIv s := by
  have fits (w : Width) (off : Nat) (endByte : off + w.bytes ≤ 12) (start : off % w.bytes = 0) :
      (Access.read (s.reg 18#5 + BitVec.ofNat 64 off) w).permitted s.mem = true := by
    rw [pointer]
    have aligned : (ivBuffer call.cpu).base.toNat % w.bytes = 0 := by
      have := call.ivAligned
      cases w <;> simp only [Width.bytes, ivBuffer] <;> omega
    exact region_access_read _ _ call.ivAccess.valid (fun p h => path.keeps_read p (call.ivAccess.bytes p h)) off w endByte aligned start
  let first := scalar (.load .double 6 18 0) 4
  have step : (first.step s).reg 18#5 = s.reg 18#5 := by
    change ((s.advance 4).put 6#5 _).reg 18#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide), Crypto.RISCV64.reg_advance]
  have observedA : (first.accesses s).drop 1 = [.read (s.reg 18#5 + 0#64) .double] := rfl
  have observedB : ((Op.loadUnsignedWord 7 18 8).accesses (first.step s)).drop 1 =
      [.read ((first.step s).reg 18#5 + 8#64) .word] := rfl
  change DataGrants [first, .loadUnsignedWord 7 18 8] s
  simp only [DataGrants, observedA, observedB, List.all_cons, List.all_nil, Bool.and_true]
  exact ⟨fits .double 0 (by decide) (by decide), by
    rw [step]
    exact first.permitted_after s _ (fits .word 8 (by decide) (by decide)), trivial⟩

private theorem stores_after_loads (s : CPU) (base : Addr)
    (sp : s.reg 2#5 = base) (localBase : s.reg 5#5 = base + 704#64)
    (writes : ∀ off w, off + w.bytes ≤ 816 → off % w.bytes = 0 →
      (Access.write (base + BitVec.ofNat 64 off) w).permitted s.mem = true) :
    DataGrants (setJ0 ++ setCounter ++ setAccumulator ++ encryptArguments) s := by
  simp only [setJ0, setCounter, setAccumulator, encryptArguments, List.cons_append, List.nil_append, DataGrants]
  simp (config := {decide := true}) [scalar, upper, jal, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write, sp, localBase, BitVec.add_assoc]
  have stable32 (m : Arm64.Memory) (p : Addr) (v : BitVec 32) (q : Addr) (w : Width) :
      (Access.write q w).permitted (m.write32 p v) = (Access.write q w).permitted m := by simp [Access.permitted]
  have stable64 (m : Arm64.Memory) (p v q : Addr) (w : Width) :
      (Access.write q w).permitted (m.write64 p v) = (Access.write q w).permitted m := by simp [Access.permitted]
  simp only [stable32, stable64]
  exact ⟨writes 720 .double (by decide) (by decide), writes 728 .word (by decide) (by decide),
    writes 732 .word (by decide) (by decide), writes 800 .double (by decide) (by decide),
    writes 808 .word (by decide) (by decide), writes 812 .word (by decide) (by decide),
    writes 768 .double (by decide) (by decide), writes 776 .double (by decide) (by decide)⟩

private theorem initial_split :
    initialArgs = (clearInitial ++ loadIv) ++ (setJ0 ++ setCounter ++ setAccumulator ++ encryptArguments) := by decide +kernel

set_option maxRecDepth 11000 in
private theorem initial_fragments :
    checkFragment 0x6e clearInitial = true ∧ checkFragment 0x92 loadIv = true ∧
    checkFragment 0x9a (setJ0 ++ setCounter ++ setAccumulator ++ encryptArguments) = true := by decide +kernel

theorem wrapper_segment {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) {off : Nat} {ops : List Op}
    (check : checkFragment off ops = true) (pc : s.pc = wrapperPC base off) (grants : DataGrants ops s) :
    Serial base s (observations ops s) (runDecoded ops s) :=
  wrapper_fragment_data check pc (path.keeps_code call.wrapperCode call.wrapperPlacement)
    call.aligned (path.keeps_placement call.wrapperPlacement) (call.permissions.preserved path.keeps_permission) call.ram grants

theorem NativePath.add_wrapper {base : Addr} {call : Invocation base} {s out : CPU} {before events : List (List Access)}
    (path : NativePath call call.cpu before s) (part : Serial base s events out) :
    NativePath call call.cpu (before ++ events) out := by
  apply path.append
  have done := NativePath.wrapper part (call.permissions.preserved path.keeps_permission) (.done out)
  simpa only [List.append_nil] using done

attribute [local irreducible] runDecoded

set_option maxRecDepth 11500 in
set_option maxHeartbeats 3600000 in
theorem initialize_native {base : Addr} (call : Invocation base) {entry s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (expanded : ExpansionResult call entry s) :
    Serial base s (observations initialArgs s) (runDecoded initialArgs s) := by
  let clear := runDecoded clearInitial s
  let iv := runDecoded loadIv clear
  have cleared := clear_initial_effect s
  have cursor : clear.pc = wrapperPC base 0x92 := by
    rw [show clear = _ from cleared]
    simp only [Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, expanded.returns, wrapper_pc_plus]
  have source : clear.reg 18#5 = call.cpu.reg 11#5 := by
    rw [show clear = _ from cleared]
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false] using expanded.work.arguments.nonce
  have runClear := wrapper_segment call path initial_fragments.1 expanded.returns (clear_grants call path expanded.stack)
  have afterClear := path.append (.wrapper runClear (call.permissions.preserved path.keeps_permission) (.done _))
  have runIv := wrapper_segment call afterClear initial_fragments.2.1 cursor (iv_load call afterClear source)
  have afterIv := afterClear.append (.wrapper runIv (call.permissions.preserved afterClear.keeps_permission) (.done _))
  have offset : iv.pc = wrapperPC base 0x9a := by
    have bound : loadIv.all Op.linear = true := by decide +kernel
    have step := Crypto.AES128CTR.RISCV64.linear_run_pc loadIv clear bound
    change iv.pc = _ at step
    rw [step, cursor, wrapper_pc_plus]
    rfl
  have saved (r : Crypto.RISCV64.Reg) (s1 : r ≠ 6#5) (s2 : r ≠ 7#5) : iv.reg r = clear.reg r := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    intro op hit
    simp only [loadIv, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact fun chosen => s1 (Option.some.inj chosen).symm
    · exact fun chosen => s2 (Option.some.inj chosen).symm
  have stack : iv.reg 2#5 = wrapperStack call.cpu := by
    rw [saved _ (by decide) (by decide), show clear = _ from cleared]
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false] using expanded.stack
  have localBase : iv.reg 5#5 = wrapperStack call.cpu + 704#64 := by
    rw [saved _ (by decide) (by decide), show clear = _ from cleared]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, if_false, if_true, expanded.stack]
  have args := wrapper_segment call afterIv initial_fragments.2.2 offset
    (stores_after_loads iv _ stack localBase (workspace_store call afterIv))
  let tail := setJ0 ++ setCounter ++ setAccumulator ++ encryptArguments
  have shape : initialArgs = (clearInitial ++ loadIv) ++ tail := initial_split
  rw [shape, run_append (clearInitial ++ loadIv) tail s, run_append clearInitial loadIv s,
    Crypto.AES128CTR.RISCV64.observations_append, Crypto.AES128CTR.RISCV64.observations_append, run_append clearInitial loadIv s]
  exact (runClear.append runIv).append args

end Crypto.AES128GCMAD.RISCV64
