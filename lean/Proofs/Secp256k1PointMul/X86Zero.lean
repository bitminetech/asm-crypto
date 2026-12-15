import Proofs.Secp256k1PointMul.X86EntryLocal

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_write64 byteView_read)
open Crypto.P256.PointLoad.X86_64 (permits_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted dataEvents dataEvents_append data_grants_of_events execute_append)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

private def zeroInstr (off i : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 (off + 8 * i)}) (.imm 0), if off = 0 ∧ i = 0 then 8 else 9⟩

private def zeroWords (off n : Nat) : List Instr := (List.range n).map (zeroInstr off)

private theorem zeroWords_succ (off n : Nat) :
    zeroWords off (n + 1) = zeroWords off n ++ [zeroInstr off n] := by
  rw [zeroWords, List.range_succ, List.map_append]
  rfl

private theorem zero_step (off i : Nat) (s : Cpu) (live : s.ms = none) :
    step (zeroInstr off i) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (off + 8 * i)) 0#64
      rip := s.rip + BitVec.ofNat 64 (zeroInstr off i).len} := by
  simp [zeroInstr, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc]

private theorem zero_run (s : Cpu) (live : s.ms = none) (off n : Nat) :
    let t := execute (zeroWords off n) s
    t.regs = s.regs ∧ t.rip = s.rip + BitVec.ofNat 64 (((zeroWords off n).map Instr.len).sum) ∧ t.ms = none ∧
      byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rsp + BitVec.ofNat 64 off) (fun _ => 0#64) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [zeroWords, execute], live, rfl⟩
  | succ n ih =>
    let t := execute (zeroWords off n) s
    obtain ⟨reg, pc, active, mem⟩ := ih
    rw [zeroWords_succ, execute_append]
    change (step (zeroInstr off n) t).regs = _ ∧ (step (zeroInstr off n) t).rip = _ ∧
      (step (zeroInstr off n) t).ms = none ∧ byteView (step (zeroInstr off n) t).mem = _
    rw [zero_step _ _ _ active]
    refine ⟨reg, ?_, active, ?_⟩
    · change t.rip + BitVec.ofNat 64 (zeroInstr off n).len = _
      rw [pc, List.map_append, List.sum_append, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · change byteView (t.mem.writeSize .q _ 0#64) = _
      rw [byteView_write64, show t.regs = _ from reg, show byteView t.mem = _ from mem,
        BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl

theorem zero_effect (s : Cpu) (live : s.ms = none) (off : Nat) :
    let t := execute (zeroCoordinate off) s
    t.regs = s.regs ∧ t.rip = s.rip + BitVec.ofNat 64 (if off = 0 then 35 else 36) ∧ t.ms = none ∧
      byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rsp + BitVec.ofNat 64 off) (fun _ => 0#64) 4 := by
  have result := zero_run s live off 4
  have len : ((zeroWords off 4).map Instr.len).sum = if off = 0 then 35 else 36 := by
    have range : List.range 4 = [0, 1, 2, 3] := rfl
    by_cases h : off = 0 <;> simp [zeroWords, zeroInstr, range, h]
  rw [len] at result
  exact result

theorem zero_data (s : Cpu) (live : s.ms = none) (off n : Nat) :
    dataEvents (zeroWords off n) s = some ((List.range n).map fun i =>
      ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (off + 8 * i), 8⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeroWords_succ, dataEvents_append, ih, List.range_succ, List.map_append]
    have regs : (execute (zeroWords off n) s).regs = s.regs := (zero_run s live off n).1
    simp [dataEvents, zeroInstr, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, regs]

theorem zero_grants {a : Authority} (s : Cpu) (live : s.ms = none) (off : Nat)
    (write : ∀ i < 4, DataPermitted a ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (off + 8 * i), 8⟩) :
    DataGrants a (zeroCoordinate off) s := by
  apply data_grants_of_events (zero_data s live off 4)
  intro access present
  obtain ⟨i, fits, rfl⟩ := List.mem_map.mp present
  exact write i (List.mem_range.mp fits)


theorem EntryFrame.zero_local {base : Val} {a : Authority} {s t : Cpu} {events} (c : Invocation base a s)
    (prior : EntryFrame base a s t events) (off : Nat) (range : off + 32 ≤ 288)
    (start : Nat) (pc : t.rip = base + BitVec.ofNat 64 start) (checked : checkFragment start (zeroCoordinate off) = true) :
    let u := execute (zeroCoordinate off) t
    EntryFrame base a s u (events ++ parentTrace (zeroCoordinate off) t) ∧
    u.regs = t.regs ∧ u.rip = t.rip + BitVec.ofNat 64 (if off = 0 then 35 else 36) ∧
    byteView u.mem = writeWords (byteView t.mem) (t.regs.get .rsp + BitVec.ofNat 64 off) (fun _ => 0#64) 4 ∧
    ∀ p, ¬(regionSlice (frame s) (568 + off) 32).Contains p → u.mem.read p = t.mem.read p := by
  let u := execute (zeroCoordinate off) t
  obtain ⟨regs, advanced, live, memory⟩ := zero_effect t prior.live off
  have valid := regionSlice_valid _ (568 + off) 32 c.stackWrite.valid (by change _ ≤ 912; omega)
  have address : (regionSlice (frame s) (568 + off) 32).base = t.regs.get .rsp + BitVec.ofNat 64 off :=
    local_base prior.stack off
  have apart (p : Val) (outside : ¬(regionSlice (frame s) (568 + off) 32).Contains p) :
      u.mem.read p = t.mem.read p := by
    have delta := caller_outside_delta _ valid p outside
    rw [address] at delta
    have stable : (byteView u.mem).cells p = (byteView t.mem).cells p := by
      rw [memory]
      exact writeWords_outside _ _ _ 4 p delta
    rw [← byteView_read, ← byteView_read]
    exact read8_of_cell _ stable
  have data := zero_grants t prior.live off (fun j bound => by
    have ready := permits_write c.stackWrite (568 + (off + 8 * j)) 8
      (by change 568 + (off + 8 * j) + 8 ≤ 912; omega)
    rwa [local_base prior.stack] at ready)
  have next := fragment_replay checked pc (prior.code c .main) (c.executable .main) data live
  have sp : u.regs.get .rsp = t.regs.get .rsp := congrArg (fun r : Regs => r.get .rsp) regs
  have after := prior.extend next live sp (fun p h => apart p (fun hit =>
    h (regionSlice_inside _ _ _ c.stackWrite.valid (by change _ ≤ 912; omega) p hit)))
  exact ⟨after, regs, advanced, memory, apart⟩

end Crypto.Secp256k1.PointMul.X86_64
