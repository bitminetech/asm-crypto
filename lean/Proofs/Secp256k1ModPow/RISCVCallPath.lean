import Proofs.Secp256k1ModPow.RISCVResult
import Proofs.Secp256k1ModPow.RISCVFrameAccess

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay Loaded fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants dataGrants_append observations)
open Crypto.HMACSHA256 (regionSlice_inside)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

private theorem run_append (a b : List Op) (s : CPU) : run (a ++ b) s = run b (run a s) :=
  List.foldl_append

private theorem opened_run (s : CPU) : run (spill ++ argumentMoves) s = opened s := rfl
private theorem copied_run {base : Addr} (c : Invocation base) : run copyOut c.loopEnd = c.copiedOut := rfl

namespace Invocation
variable {base : Addr} (c : Invocation base)

attribute [local irreducible] opened loopStart loopEnd copiedOut returned Access.permitted

theorem local_stack : (opened c.cpu).reg 2 = (stack c.cpu).base + 32#64 := by
  rw [c.opened_state.stack]
  change c.cpu.reg 2 - 208#64 = c.cpu.reg 2 - 240#64 + 32#64
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem read_frame : ReadWindow c.cpu (stack c.cpu).base 240 :=
  Readable.window (r := stack c.cpu) ⟨c.stack_valid, c.stack_aligned, c.stackRead⟩

theorem write_frame : WriteWindow c.cpu (stack c.cpu).base 240 :=
  Writable.window (r := stack c.cpu) ⟨c.stack_valid, c.stack_aligned, c.stackWrite⟩

private theorem save_allowed (i : Fin 13) :
    (Access.write (c.cpu.reg 2 - 208#64 + BitVec.ofNat 64 (96 + 8 * i.val)) .double).permitted c.cpu.mem = true := by
  rw [← c.opened_state.stack, c.local_stack, BitVec.add_assoc,
    ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
  have := i.isLt
  apply c.write_frame (32 + (96 + 8 * i.val)) (by omega) (by omega)

private theorem prelude_data : DataGrants (spill ++ argumentMoves) c.cpu := by
  rw [dataGrants_append]
  exact ⟨spill_data c.cpu c.save_allowed, ⟨rfl, rfl, rfl, trivial⟩⟩

private theorem opened_allowed (a : Access) (allowed : a.permitted c.cpu.mem = true) :
    a.permitted (opened c.cpu).mem = true := by
  rw [← opened_run]
  exact run_allowed_after _ c.cpu a allowed

private theorem initial_base_data : DataGrants copyBase (opened c.cpu) := by
  let s := opened c.cpu
  rw [copy_base_shape]
  apply copy_data s 10 2 0 0 4 2 4 (by decide) (by decide)
  · intro i hi
    have src : s.reg 10 = (input c.cpu).base := c.opened_state.source
    rw [src, Nat.zero_add]
    have read := c.source.window (8 * i) (by omega) (by change 8 * i + 8 ≤ 32; omega)
    exact c.opened_allowed _ read
  · intro i hi
    have base : s.reg 2 = (stack c.cpu).base + 32#64 := c.local_stack
    rw [base, Nat.zero_add, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
    have write := c.write_frame (32 + 8 * i) (by omega) (by omega)
    exact c.opened_allowed _ write

private theorem initial_one_data : DataGrants copyOne (run copyBase (opened c.cpu)) := by
  let s := opened c.cpu
  let u := run copyBase s
  have reg (r : Crypto.RISCV64.Reg) (kept : r ≠ 5#5) : u.reg r = s.reg r := by
    unfold u
    rw [copy_base_shape]
    exact copy_keeps_register s 10 2 0 0 4 2 4 (by decide) r kept
  rw [copy_one_shape]
  apply copy_data u 19 2 40 32 4 2 4 (by decide) (by decide)
  · intro i hi
    have ptr : s.reg 19 = (configuration c.cpu).base := c.opened_state.table
    rw [reg 19 (by decide), ptr]
    apply run_allowed_after copyBase s _
    have read := c.table.window (40 + 8 * i) (by omega) (by change 40 + 8 * i + 8 ≤ 104; omega)
    exact c.opened_allowed _ read
  · intro i hi
    have ptr : s.reg 2 = (stack c.cpu).base + 32#64 := c.local_stack
    rw [reg 2 (by decide), ptr, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
    apply run_allowed_after copyBase s _
    exact c.opened_allowed _ (c.write_frame (32 + (32 + 8 * i)) (by omega) (by omega))

theorem entry_grants : DataGrants enter c.cpu := by
  rw [entry_split, dataGrants_append, dataGrants_append, dataGrants_append]
  have setCounter (s : CPU) : DataGrants [countValue] s := ⟨rfl, trivial⟩
  have prelude : execute (spill ++ argumentMoves) c.cpu = opened c.cpu := opened_run c.cpu
  have second : execute ((spill ++ argumentMoves) ++ copyBase) c.cpu = run copyBase (opened c.cpu) := by
    rw [show execute ((spill ++ argumentMoves) ++ copyBase) c.cpu =
      run copyBase (execute (spill ++ argumentMoves) c.cpu) from List.foldl_append, prelude]
  refine ⟨⟨⟨c.prelude_data, ?_⟩, ?_⟩, setCounter _⟩
  · rw [prelude]
    exact c.initial_base_data
  · change DataGrants copyOne (execute ((spill ++ argumentMoves) ++ copyBase) c.cpu)
    rw [second]
    exact c.initial_one_data

theorem entry_path : Replay (imagesAt base) c.cpu (observations enter c.cpu) c.loopStart := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have path := fragment_replay entry_checked pc c.code (c.executable .power) c.entry_grants
  have target : execute enter c.cpu = c.loopStart := c.entry_exact
  rw [target] at path
  exact path

theorem work_base : (workArea c.loopStart).base = (stack c.cpu).base := by
  rw [c.ready_pointers.work_area, c.opened_area]
  exact BitVec.add_zero _

theorem entry_resources : ReplayResources base c.loopStart := by
  have path := c.entry_path
  refine ⟨path.keeps_code c.code, fun r => path.keeps_exec (c.executable r), ?_⟩
  constructor
  · rw [c.work_base]
    exact fun off align fits => path.keeps_access _ (c.read_frame off align (by omega))
  · rw [c.work_base]
    exact fun off align fits => path.keeps_access _ (c.write_frame off align (by omega))
  · rw [c.ready_pointers.exponent_region, c.opened_exp]
    exact fun off align fits => path.keeps_access _ (c.exponent.window off align fits)
  · have same : (tableRegion c.loopStart).base = (configuration c.cpu).base := by
      rw [c.ready_pointers.table_region, c.opened_table]
      exact BitVec.add_zero _
    rw [same]
    exact fun off align fits => path.keeps_access _ (c.table.window off align (by change off + 8 ≤ 104; omega))

theorem loop_path : Replay (imagesAt base) c.loopStart (loopTrace 256 c.loopStart) c.loopEnd := by
  unfold loopEnd
  exact loop_replay 256 c.loopStart c.entry_resources (by decide) (fun _ => c.loop_begin)
    (fun _ => c.entered.index) c.ready_round

theorem entering_exit : (c.loopEnd.reg 2) = (stack c.cpu).base + 32#64 :=
  c.loop_stack.trans (c.opened_state.stack.symm.trans c.local_stack)

theorem exit_grants : DataGrants leave c.loopEnd := by
  let s := c.loopEnd
  have prior := c.entry_path.append c.loop_path
  have copyUsed : DataGrants copyOut s := by
    rw [copy_out_shape]
    apply copy_data s 2 9 32 0 2 4 4 (by decide) (by decide)
    · intro i hi
      have base : s.reg 2 = (stack c.cpu).base + 32#64 := c.entering_exit
      rw [base, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
      exact prior.keeps_access _ (c.read_frame (32 + (32 + 8 * i)) (by omega) (by omega))
    · intro i hi
      have addr : s.reg 9 = (destination c.cpu).base := c.loop_dest
      rw [addr, Nat.zero_add]
      exact prior.keeps_access _ (c.target.window (8 * i) (by omega) (by change 8 * i + 8 ≤ 32; omega))
  have candidate : ∀ i : Fin 13, (Access.read (c.copiedOut.reg 2 + BitVec.ofNat 64 (96 + 8 * i.val)) .double).permitted c.copiedOut.mem = true := by
    intro i
    have base : c.copiedOut.reg 2 = (stack c.cpu).base + 32#64 :=
      (c.copied_frame.2.2 2 (by decide)).trans c.entering_exit
    rw [base, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
    have bytes := i.isLt
    have ready := prior.keeps_access _ (c.read_frame (32 + (96 + 8 * i.val)) (by omega) (by omega))
    rw [← copied_run c]
    exact run_allowed_after copyOut s _ ready
  rw [exit_split, show copyWords 9 2 0 32 2 4 = copyOut from rfl, dataGrants_append]
  rw [dataGrants_append]
  refine ⟨⟨copyUsed, ?_⟩, ?_⟩
  · exact ⟨rfl, trivial⟩
  change DataGrants unspill (execute (copyOut ++ [clearStatus]) c.loopEnd)
  rw [show execute (copyOut ++ [clearStatus]) c.loopEnd = clearStatus.step (execute copyOut c.loopEnd) by unfold execute; rw [List.foldl_append]; rfl]
  rw [show execute copyOut c.loopEnd = c.copiedOut from copied_run c]
  exact unspill_data _ (by
    intro i
    rw [(clear_effect c.copiedOut).1, (clear_effect c.copiedOut).2.2]
    exact candidate i)

def trace : List (List Access) :=
  (observations enter c.cpu ++ loopTrace 256 c.loopStart) ++ observations leave c.loopEnd

theorem execution : Replay (imagesAt base) c.cpu c.trace c.returned := by
  have first := c.entry_path.append c.loop_path
  have endOfLoop := fragment_replay exit_checked c.loop_pc (first.keeps_code c.code) (first.keeps_exec (c.executable .power))
    c.exit_grants
  unfold returned
  exact first.append endOfLoop

end Invocation

end Crypto.Secp256k1.ModPow.RISCV64
