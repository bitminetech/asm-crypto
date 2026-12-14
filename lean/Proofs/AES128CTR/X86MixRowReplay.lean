import Proofs.AES128CTR.X86MixPlanes
import Proofs.AES128CTR.X86MixTransferReplay
import Proofs.AES128CTR.X86RipAccess
import Proofs.AES128CTR.X86PublicFragment

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (DataPermitted)

def MixLiteralPermissions (base : Val) (a : Authority) : Prop :=
  ∀ off, literalsOffset ≤ off → off + 8 ≤ literalsOffset + 136 →
    DataPermitted a ⟨false, base + BitVec.ofNat 64 off, 8⟩

def allowedMixOperand (event : DataAccess) : Bool :=
  !event.write && event.bytes == 8 && decide (literalsOffset ≤ event.address.toNat ∧ event.address.toNat + 8 ≤ literalsOffset + 136)

theorem mix_rip_data (base : Val) (a : Authority) (s : Cpu) (off : Nat) (ops : List Instr)
    (pc : s.rip = mixPC base off) (live : (execute ops s).ms = none)
    (check : ops.all (fun i => operationChecked i && linear i) = true)
    (reads : List DataAccess) (observed : ripOperands ops (mixOffset + off) = some reads)
    (bounded : reads.all allowedMixOperand = true) (rights : MixLiteralPermissions base a) :
    DataGrants a ops s := by
  apply DataGrants.of_rip base s ops (mixOffset + off) pc live check reads observed
  intro ev seen
  have allowed := List.all_eq_true.mp bounded ev seen
  simp only [allowedMixOperand, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at allowed
  obtain ⟨⟨direction, bytes⟩, low, high⟩ := allowed
  have address : BitVec.ofNat 64 ev.address.toNat = ev.address := BitVec.ofNat_toNat 64 ev.address
  have granted := rights ev.address.toNat low high
  change DataPermitted a ⟨ev.write, base + ev.address, ev.bytes⟩
  rw [direction, bytes]
  simpa only [address] using granted

set_option maxRecDepth 8192 in
theorem mix_row_fragments_checked :
    checkFragment .mix 9 [mixReadIndexed .r8 .rdi] = true ∧
    checkFragment .mix 0xd shiftRowsCode = true ∧
    checkFragment .mix 0x7d (mixColumnGate 0x47#64) = true ∧
    checkFragment .mix 0x82 (rotateOneCode ++ rotateTwoCode) = true ∧
    checkFragment .mix 0xc5 [mixWriteIndexed .rsp .r10] = true ∧
    checkFragment .mix 0xc9 ([mixWriteIndexed .rdi .r9] ++ mixLatch (-0xcf#64) 6) = true := by
  decide +kernel

private theorem indexed_read_data (a : Authority) (s : Cpu) (dst reg : GPR)
    (granted : DataPermitted a ⟨false, mixIndexedAddress s reg, 8⟩) : DataGrants a [mixReadIndexed dst reg] s := by
  refine ⟨⟨_, indexed_read_observation s dst reg, ?_⟩, True.intro⟩
  intro obs found
  obtain rfl := List.mem_singleton.mp found
  exact granted

private theorem indexed_write_data (a : Authority) (s : Cpu) (reg src : GPR)
    (granted : DataPermitted a ⟨true, mixIndexedAddress s reg, 8⟩) : DataGrants a [mixWriteIndexed reg src] s := by
  refine ⟨⟨[⟨true, mixIndexedAddress s reg, 8⟩], ?_, ?_⟩, True.intro⟩
  · simp [mixWriteIndexed, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, mixIndexed, mixIndexedAddress]
  · intro obs found
    obtain rfl := List.mem_singleton.mp found
    exact granted

def mixRowGateEvents (s : Cpu) : List Event :=
  (observations [mixReadIndexed .r8 .rdi] s ++ observations shiftRowsCode (step (mixReadIndexed .r8 .rdi) s)) ++
    observations (mixColumnGate 0x47#64) (mixRowInputs s)

def mixRowStageEvents (s : Cpu) : List Event :=
  mixRowGateEvents s ++ if s.regs.get .rdx = 0#64 then [] else
    observations (rotateOneCode ++ rotateTwoCode) (mixRowGate s) ++
      observations [mixWriteIndexed .rsp .r10] (rotateColumns (mixRowGate s))

def mixRowCycleEvents (s : Cpu) : List Event :=
  mixRowStageEvents s ++ observations ([mixWriteIndexed .rdi .r9] ++ mixLatch (-0xcf#64) 6) (mixRowStage s)

def mixRowsEvents (s : Cpu) : Nat → List Event
  | 0 => []
  | n + 1 => mixRowsEvents s n ++ mixRowCycleEvents (runMixRows s n)

attribute [local irreducible] mixRowGate mixRowStage

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem row_gate_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none) (pc : s.rip = mixPC base 9)
    (rows : ShiftRowsLiterals base s.mem) (skip : canonical (mixPC base 0xc9) = true)
    (input : DataPermitted a ⟨false, mixIndexedAddress s .rdi, 8⟩)
    (rights : MixLiteralPermissions base a) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (mixRowGateEvents s) (mixRowGate s) ∧ (mixRowGateEvents s).length ≤ 29 := by
  let loaded := step (mixReadIndexed .r8 .rdi) s
  let shifted := mixRowInputs s
  have load := mix_read_indexed_effect s .r8 .rdi live
  have active : loaded.ms = none := (congrArg Cpu.ms load).trans live
  have afterRead : loaded.rip = mixPC base 0xd := by rw [show loaded.rip = _ from congrArg Cpu.rip load, pc, mix_pc_add]
  have data : ShiftRowsLiterals base loaded.mem := by rw [show loaded.mem = s.mem by rw [show loaded = _ from load]]; exact rows
  have read := fragment_observed mix_row_fragments_checked.1 (pc.trans (mix_at base _))
    code entry (indexed_read_data a s _ _ input) active
  obtain ⟨_, frame, next⟩ := shift_rows_effect loaded base active afterRead data
  let accesses := (ripOperands shiftRowsCode (mixOffset + 0xd)).getD []
  have operands : ripOperands shiftRowsCode (mixOffset + 0xd) = some accesses := by decide +kernel
  have body := fragment_observed mix_row_fragments_checked.2.1 (afterRead.trans (mix_at base _))
    (read.keeps_code entry code) entry (mix_rip_data base a loaded 0xd shiftRowsCode afterRead frame.active
      (by decide +kernel) accesses operands (by decide +kernel) rights) frame.active
  have front := read.append body
  have atGate : shifted.rip = mixPC base 0x7d := next
  have running : shifted.ms = none := frame.active
  have gate := mix_row_gate_effect s base live pc rows skip
  have guarded := fragment_observed mix_row_fragments_checked.2.2.1 (atGate.trans (mix_at base _))
    (front.keeps_code entry code) entry ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
    (show (execute (mixColumnGate 0x47#64) shifted).ms = none by simpa only [shifted, mixRowGate] using gate.2.2.2.1)
  have branch : CtrNativeRun base a shifted (observations (mixColumnGate 0x47#64) shifted) (mixRowGate s) := by
    simpa only [shifted, mixRowGate] using guarded
  refine ⟨front.append branch, ?_⟩
  simp only [mixRowGateEvents, List.length_append, observations_length]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row_stage_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none) (pc : s.rip = mixPC base 9)
    (rows : ShiftRowsLiterals base s.mem) (rotations : RotationLiterals base s.mem) (skip : canonical (mixPC base 0xc9) = true)
    (input : DataPermitted a ⟨false, mixIndexedAddress s .rdi, 8⟩)
    (scratch : s.regs.get .rdx ≠ 0#64 → DataPermitted a ⟨true, mixIndexedAddress s .rsp, 8⟩)
    (rights : MixLiteralPermissions base a) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (mixRowStageEvents s) (mixRowStage s) ∧ (mixRowStage s).rip = mixPC base 0xc9 ∧
      (mixRowStage s).ms = none ∧
      (∀ r, keepRowRegister r → (mixRowStage s).regs.get r = s.regs.get r) ∧ (mixRowStageEvents s).length ≤ 46 := by
  let tested := mixRowGate s
  obtain ⟨front, headSize⟩ := row_gate_native base a s live pc rows skip input rights code entry
  obtain ⟨_, regs, mem, active, cursor⟩ := mix_row_gate_effect s base live pc rows skip
  unfold mixRowStage mixRowStageEvents
  dsimp only
  by_cases last : s.regs.get .rdx = 0#64
  · simp only [if_pos last, List.append_nil]
    exact ⟨front, by rw [cursor, if_pos last], active, regs, by omega⟩
  · simp only [if_neg last]
    let out := rotateColumns tested
    let ops := rotateOneCode ++ rotateTwoCode
    have next : tested.rip = mixPC base 0x82 := by rw [show tested.rip = _ from cursor, if_neg last]
    have masks : RotationLiterals base tested.mem := by rw [mem]; exact rotations
    obtain ⟨_, _, frame, position⟩ := mix_rotate_effect tested base active next masks
    have formula : execute ops tested = out := by simp only [out, ops, rotateColumns, execute, List.foldl_append]
    have running : (execute ops tested).ms = none := by rw [formula]; exact frame.active
    let accesses := (ripOperands ops (mixOffset + 0x82)).getD []
    have rotated := fragment_observed mix_row_fragments_checked.2.2.2.1 (next.trans (mix_at base _))
      (front.keeps_code entry code) entry (mix_rip_data base a tested 0x82 ops next running (by decide +kernel)
        accesses (by decide +kernel) (by decide +kernel) rights) running
    rw [formula] at rotated
    have before := front.append rotated
    have kept (r : GPR) (safe : keepRowRegister r) : out.regs.get r = s.regs.get r :=
      (frame.regs _ safe.1 safe.2.2.1 safe.2.2.2.1 safe.2.2.2.2).trans (regs r safe)
    have granted : DataPermitted a ⟨true, mixIndexedAddress out .rsp, 8⟩ := by
      rw [mixIndexedAddress, kept .rsp (by decide), kept .rcx (by decide)]
      exact scratch last
    have store := mix_write_indexed_effect out .rsp .r10 frame.active
    have back := fragment_observed mix_row_fragments_checked.2.2.2.2.1
      ((show out.rip = mixPC base 0xc5 from position).trans (mix_at base _)) (before.keeps_code entry code) entry
      (indexed_write_data a out _ _ granted) ((congrArg Cpu.ms store).trans frame.active)
    have finish : (step (mixWriteIndexed .rsp .r10) out).rip = mixPC base 0xc9 := by
      rw [store]
      change out.rip + 4#64 = _
      rw [show out.rip = mixPC base 0xc5 from position, mix_pc_add base 0xc5 4]
    have stabilize (r : GPR) (safe : keepRowRegister r) : (step (mixWriteIndexed .rsp .r10) out).regs.get r = s.regs.get r := by
      rw [store]
      exact kept _ safe
    rw [← List.append_assoc]
    exact ⟨before.append back, finish, (congrArg Cpu.ms store).trans frame.active, stabilize,
      by simp only [List.length_append, observations_length, List.length_singleton,
         show (rotateOneCode ++ rotateTwoCode).length = 16 by decide +kernel]; omega⟩

set_option maxRecDepth 8192 in
private theorem row_cycle_native (base : Val) (a : Authority) (s : Cpu) (i : Fin 8) (live : s.ms = none)
    (pc : s.rip = mixPC base 9) (index : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (rows : ShiftRowsLiterals base s.mem) (rotations : RotationLiterals base s.mem)
    (skip : canonical (mixPC base 0xc9) = true) (loop : canonical (mixPC base 9) = true)
    (input : DataPermitted a ⟨false, mixIndexedAddress s .rdi, 8⟩)
    (scratch : s.regs.get .rdx ≠ 0#64 → DataPermitted a ⟨true, mixIndexedAddress s .rsp, 8⟩)
    (output : DataPermitted a ⟨true, mixIndexedAddress s .rdi, 8⟩)
    (rights : MixLiteralPermissions base a) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (mixRowCycleEvents s) (mixRowCycle s) ∧ (mixRowCycleEvents s).length ≤ 50 := by
  let ready := mixRowStage s
  obtain ⟨front, cursor, running, regs, headSize⟩ := row_stage_native base a s live pc rows rotations skip
    input scratch rights code entry
  have granted : DataPermitted a ⟨true, mixIndexedAddress ready .rdi, 8⟩ := by
    rw [mixIndexedAddress, regs .rdi (by decide), regs .rcx (by decide)]
    exact output
  have data := (data_grants_append a [mixWriteIndexed .rdi .r9] (mixLatch (-0xcf#64) 6) ready).mpr
    ⟨indexed_write_data a ready _ _ granted, ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩⟩
  have status := (mix_row_cycle_effect s base i live pc index rows rotations skip loop).2.1
  have shape : execute ([mixWriteIndexed .rdi .r9] ++ mixLatch (-0xcf#64) 6) ready = mixRowCycle s := rfl
  have status' : (execute ([mixWriteIndexed .rdi .r9] ++ mixLatch (-0xcf#64) 6) ready).ms = none := by rw [shape]; exact status
  have back := fragment_observed mix_row_fragments_checked.2.2.2.2.2 (cursor.trans (mix_at base _))
    (front.keeps_code entry code) entry data status'
  rw [shape] at back
  exact ⟨front.append back, by
    simp only [mixRowCycleEvents, List.length_append, observations_length,
      show ([mixWriteIndexed .rdi .r9] ++ mixLatch (-0xcf#64) 6).length = 4 from rfl]
    omega⟩

structure MixRowPermissions (a : Authority) (s : Cpu) : Prop where
  input : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (s.regs.get .rdi) i, 8⟩
  scratch : s.regs.get .rdx ≠ 0#64 → ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (s.regs.get .rsp) i, 8⟩
  output : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (s.regs.get .rdi) i, 8⟩

attribute [local irreducible] mixRowCycle

set_option maxRecDepth 8192 in
theorem mix_rows_observed (base : Val) (a : Authority) (s : Cpu) (n : Nat) (bound : n ≤ 8) (live : s.ms = none)
    (pc : s.rip = mixPC base 9) (count : s.regs.get .rcx = 0#64)
    (rows : ShiftRowsLiterals base s.mem) (rotations : RotationLiterals base s.mem)
    (skip : canonical (mixPC base 0xc9) = true) (loop : canonical (mixPC base 9) = true)
    (geometry : MixRowsMemory base s) (perms : MixRowPermissions a s) (rights : MixLiteralPermissions base a)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (mixRowsEvents s n) (runMixRows s n) ∧ (mixRowsEvents s n).length ≤ 50 * n := by
  induction n with
  | zero => exact ⟨.nil s, Nat.le_refl 0⟩
  | succ n ih =>
    let before := runMixRows s n
    let i : Fin 8 := ⟨n, by omega⟩
    obtain ⟨front, headSize⟩ := ih (by omega)
    have progress := mix_rows_effect base s n (by omega) live pc count rows rotations skip loop geometry
    have atLoop : before.rip = mixPC base 9 := by rw [progress.pc, if_pos (by omega : n < 8)]
    have data : mixIndexedAddress before .rdi = laneAddress (s.regs.get .rdi) i := by
      rw [indexed_lane_address _ _ i progress.index, progress.regs _ (by decide) (by decide)]
    have temp : mixIndexedAddress before .rsp = laneAddress (s.regs.get .rsp) i := by
      rw [indexed_lane_address _ _ i progress.index, progress.regs _ (by decide) (by decide)]
    have mode : before.regs.get .rdx = s.regs.get .rdx := progress.regs _ (by decide) (by decide)
    obtain ⟨back, tailSize⟩ := row_cycle_native base a before i progress.live atLoop progress.index
      (row_masks_preserved base progress.literals rows) (rotation_masks_preserved base progress.literals rotations) skip loop
      (by rw [data]; exact perms.input i) (by rw [mode, temp]; exact fun h => perms.scratch h i) (by rw [data]; exact perms.output i)
      rights (front.keeps_code entry code) entry
    exact ⟨front.append back, by
      rw [mixRowsEvents, List.length_append, Nat.mul_succ]
      change (mixRowCycleEvents (runMixRows s n)).length ≤ 50 at tailSize
      omega⟩

theorem mix_rows_native (base : Val) (a : Authority) (s : Cpu) (n : Nat) (bound : n ≤ 8) (live : s.ms = none)
    (pc : s.rip = mixPC base 9) (count : s.regs.get .rcx = 0#64)
    (rows : ShiftRowsLiterals base s.mem) (rotations : RotationLiterals base s.mem)
    (skip : canonical (mixPC base 0xc9) = true) (loop : canonical (mixPC base 9) = true)
    (geometry : MixRowsMemory base s) (perms : MixRowPermissions a s) (rights : MixLiteralPermissions base a)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (runMixRows s n) ∧ events.length ≤ 50 * n :=
  ⟨_, mix_rows_observed base a s n bound live pc count rows rotations skip loop geometry perms rights code entry⟩

private def rowRegisters : List GPR := [.rdi, .rsp, .rcx, .rdx]

set_option maxRecDepth 8192 in
private theorem row_gate_public (base : Val) {s t : Cpu} (same : PublicRegisters rowRegisters s t)
    (pc : s.rip = mixPC base 9) (liveS : s.ms = none) (liveT : t.ms = none)
    (rowsS : ShiftRowsLiterals base s.mem) (rowsT : ShiftRowsLiterals base t.mem) :
    mixRowGateEvents s = mixRowGateEvents t := by
  have live (u : Cpu) (active : u.ms = none) :
      (execute [mixReadIndexed .r8 .rdi] u).ms = none := (congrArg Cpu.ms (mix_read_indexed_effect u .r8 .rdi active)).trans active
  obtain ⟨load, _⟩ := public_fragment same (ops := [mixReadIndexed .r8 .rdi]) (by decide +kernel) (live s liveS) (live t liveT)
  have effectS := mix_row_inputs_effect s base liveS pc rowsS
  have effectT := mix_row_inputs_effect t base liveT (same.pc.symm.trans pc) rowsT
  let left := step (mixReadIndexed .r8 .rdi) s
  let right := step (mixReadIndexed .r8 .rdi) t
  have cursor : left.rip = right.rip := by
    dsimp only [left, right]
    rw [mix_read_indexed_effect s .r8 .rdi liveS, mix_read_indexed_effect t .r8 .rdi liveT]
    change s.rip + 4#64 = t.rip + 4#64
    rw [same.pc]
  have shift := (public_fragment (ops := shiftRowsCode) (known := []) ⟨cursor, by simp⟩
    (by decide +kernel) effectS.2.2.2.1 effectT.2.2.2.1).1
  have gate := mix_gate_public 0x47#64 (effectS.2.2.2.2.trans effectT.2.2.2.2.symm) effectS.2.2.2.1 effectT.2.2.2.1
  exact congrArg₂ List.append (congrArg₂ List.append load shift) gate

set_option maxRecDepth 8192 in
private theorem row_stage_public (base : Val) {s t : Cpu} (same : PublicRegisters rowRegisters s t)
    (pc : s.rip = mixPC base 9) (liveS : s.ms = none) (liveT : t.ms = none)
    (rowsS : ShiftRowsLiterals base s.mem) (rowsT : ShiftRowsLiterals base t.mem)
    (rotS : RotationLiterals base s.mem) (rotT : RotationLiterals base t.mem)
    (skip : canonical (mixPC base 0xc9) = true) :
    mixRowStageEvents s = mixRowStageEvents t := by
  have pcT := same.pc.symm.trans pc
  have front := row_gate_public base same pc liveS liveT rowsS rowsT
  have mode := same.values .rdx (by simp [rowRegisters])
  unfold mixRowStageEvents
  rw [front, mode]
  by_cases last : t.regs.get .rdx = 0#64
  · rw [if_pos last, if_pos last]
  · rw [if_neg last, if_neg last]
    obtain ⟨_, rs, ms, as, cs⟩ := mix_row_gate_effect s base liveS pc rowsS skip
    obtain ⟨_, rt, mt, activeT, ct⟩ := mix_row_gate_effect t base liveT pcT rowsT skip
    have cursorS : (mixRowGate s).rip = mixPC base 0x82 := by rw [cs, mode, if_neg last]
    have cursorT : (mixRowGate t).rip = mixPC base 0x82 := by rw [ct, if_neg last]
    obtain ⟨_, _, fs, ps⟩ := mix_rotate_effect (mixRowGate s) base as cursorS (by rw [ms]; exact rotS)
    obtain ⟨_, _, ft, pt⟩ := mix_rotate_effect (mixRowGate t) base activeT cursorT (by rw [mt]; exact rotT)
    have execution (u : Cpu) : execute (rotateOneCode ++ rotateTwoCode) u = rotateColumns u := by
      simp only [rotateColumns, execute, List.foldl_append]
    have rotate := (public_fragment (ops := rotateOneCode ++ rotateTwoCode) (known := [])
      ⟨cursorS.trans cursorT.symm, by simp⟩ (by decide +kernel)
      (by rw [execution]; exact fs.active) (by rw [execution]; exact ft.active)).1
    have publicRotated : PublicRegisters [.rsp, .rcx] (rotateColumns (mixRowGate s)) (rotateColumns (mixRowGate t)) := by
      refine ⟨ps.trans pt.symm, ?_⟩
      intro r member
      have keep : keepRowRegister r := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> decide
      have known : r ∈ rowRegisters := by simpa [rowRegisters] using (List.mem_cons_of_mem .rdi (List.mem_append_left [.rdx] member))
      have left := (fs.regs r keep.1 keep.2.2.1 keep.2.2.2.1 keep.2.2.2.2).trans (rs r keep)
      have right := (ft.regs r keep.1 keep.2.2.1 keep.2.2.2.1 keep.2.2.2.2).trans (rt r keep)
      exact left.trans ((same.values r known).trans right.symm)
    have storeLive (u : Cpu) (active : u.ms = none) :
        (execute [mixWriteIndexed .rsp .r10] u).ms = none := (congrArg Cpu.ms (mix_write_indexed_effect u .rsp .r10 active)).trans active
    have store := (public_fragment publicRotated (ops := [mixWriteIndexed .rsp .r10]) (by decide +kernel)
      (storeLive _ fs.active) (storeLive _ ft.active)).1
    rw [rotate, store]

set_option maxRecDepth 8192 in
private theorem row_cycle_public (base : Val) {s t : Cpu} (same : PublicRegisters rowRegisters s t)
    (pc : s.rip = mixPC base 9) (liveS : s.ms = none) (liveT : t.ms = none)
    (rowsS : ShiftRowsLiterals base s.mem) (rowsT : ShiftRowsLiterals base t.mem)
    (rotS : RotationLiterals base s.mem) (rotT : RotationLiterals base t.mem)
    (skip : canonical (mixPC base 0xc9) = true) :
    mixRowCycleEvents s = mixRowCycleEvents t := by
  have front := row_stage_public base same pc liveS liveT rowsS rowsT rotS rotT skip
  obtain ⟨_, keptS, activeS, nextS⟩ := mix_row_effect s base liveS pc rowsS rotS skip
  obtain ⟨_, keptT, activeT, nextT⟩ := mix_row_effect t base liveT (same.pc.symm.trans pc) rowsT rotT skip
  have storePC (u : Cpu) (next : (runMixRow u).rip = mixPC base 0xcd) (active : (runMixRow u).ms = none) :
      (mixRowStage u).rip = mixPC base 0xc9 := by
    have live : (mixRowStage u).ms = none := Crypto.Poly1305.X86_64.execute_live_before [mixWriteIndexed .rdi .r9] _ active
    have written := congrArg Cpu.rip (mix_write_indexed_effect (mixRowStage u) .rdi .r9 live)
    change (runMixRow u).rip = (mixRowStage u).rip + 4#64 at written
    rw [next, ← mix_pc_add base 0xc9 4] at written
    exact (BitVec.add_left_inj 4#64).mp written.symm
  have storeState (u : Cpu) (active : (runMixRow u).ms = none) (r : GPR) :
      (runMixRow u).regs.get r = (mixRowStage u).regs.get r := by
    have live : (mixRowStage u).ms = none := Crypto.Poly1305.X86_64.execute_live_before [mixWriteIndexed .rdi .r9] _ active
    unfold runMixRow
    rw [mix_write_indexed_effect _ .rdi .r9 live]
  have ready : PublicRegisters [.rdi, .rcx] (mixRowStage s) (mixRowStage t) := by
    refine ⟨(storePC s nextS activeS).trans (storePC t nextT activeT).symm, ?_⟩
    intro r member
    have kept : keepRowRegister r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> decide
    have known : r ∈ rowRegisters := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> simp [rowRegisters]
    rw [← storeState s activeS r, ← storeState t activeT r, keptS r kept, keptT r kept]
    exact same.values r known
  have store := (public_fragment (ops := [mixWriteIndexed .rdi .r9]) ready (by decide +kernel) activeS activeT).1
  have latch := mix_latch_public (-0xcf#64) 6 (nextS.trans nextT.symm) activeS activeT
  unfold mixRowCycleEvents
  simp only [observations_append, front, store]
  change _ ++ (_ ++ observations (mixLatch (-0xcf#64) 6) (runMixRow s)) =
    _ ++ (_ ++ observations (mixLatch (-0xcf#64) 6) (runMixRow t))
  rw [latch]

set_option maxRecDepth 8192 in
theorem mix_rows_public (base : Val) {s t : Cpu}
    (same : PublicRegisters [.rdi, .rsp, .rcx, .rdx] s t) (n : Nat) (bound : n ≤ 8)
    (pc : s.rip = mixPC base 9) (count : s.regs.get .rcx = 0#64) (liveS : s.ms = none) (liveT : t.ms = none)
    (rowsS : ShiftRowsLiterals base s.mem) (rowsT : ShiftRowsLiterals base t.mem)
    (rotS : RotationLiterals base s.mem) (rotT : RotationLiterals base t.mem)
    (skip : canonical (mixPC base 0xc9) = true) (loop : canonical (mixPC base 9) = true)
    (geometryS : MixRowsMemory base s) (geometryT : MixRowsMemory base t) :
    mixRowsEvents s n = mixRowsEvents t n := by
  have pcT := same.pc.symm.trans pc
  have countT := (same.values .rcx (by simp)).symm.trans count
  induction n with
  | zero => rfl
  | succ n ih =>
    have smaller : n ≤ 8 := by omega
    have more : n < 8 := by omega
    have left := mix_rows_effect base s n smaller liveS pc count rowsS rotS skip loop geometryS
    have right := mix_rows_effect base t n smaller liveT pcT countT rowsT rotT skip loop geometryT
    have state : PublicRegisters rowRegisters (runMixRows s n) (runMixRows t n) := by
      refine ⟨left.pc.trans right.pc.symm, ?_⟩
      intro r member
      by_cases index : r = .rcx
      · rw [index]; exact left.index.trans right.index.symm
      · have keep : keepRowRegister r := by
          simp only [rowRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl <;> decide
        rw [left.regs r keep index, right.regs r keep index]
        exact same.values r member
    have tail := row_cycle_public base state (by rw [left.pc, if_pos more]) left.live right.live
      (row_masks_preserved base left.literals rowsS) (row_masks_preserved base right.literals rowsT)
      (rotation_masks_preserved base left.literals rotS) (rotation_masks_preserved base right.literals rotT) skip
    exact congrArg₂ List.append (ih smaller) tail

end Crypto.AES128CTR.X86_64
