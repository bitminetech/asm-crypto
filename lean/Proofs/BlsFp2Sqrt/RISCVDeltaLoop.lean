import Proofs.BlsFp2Sqrt.RISCVZeroStage

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access reg_advance reg_zero memory_advance pc_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append observations_append data_grants_append
  linear_run_pc run_keeps_register)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sized_phase_grants sizedPhaseChecked SizedWindows)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.BlsFp2Sqrt (mask)

def deltaPacket : List Op := chooseDelta ++ [deltaBranch]
def deltaHead := chooseDelta.take 6
def deltaTail := chooseDelta.drop 6 ++ [deltaBranch]
def deltaIteration (s : CPU) := deltaBranch.step (runDecoded chooseDelta s)

structure DeltaIteration (s out : CPU) (real : Bool) (n : Nat) : Prop where
  effect : out.mem = s.mem.write64 (s.reg 11)
    (if real then s.mem.read64 (s.reg 12) else s.mem.read64 (s.reg 11))
  dst : out.reg 11 = s.reg 11+8#64
  src : out.reg 12 = s.reg 12+8#64
  mask : out.reg 15 = s.reg 15
  count : out.reg 13 = BitVec.ofNat 64 n
  pc : out.pc = if n = 0 then s.pc+20#64 else s.pc

private theorem branch_delta (s : CPU) :
    deltaBranch.step s = if s.reg 13 = 0 then s.advance 2 else { s with pc := s.pc - 18#64 } := by
  change (if s.reg 13 != s.reg 0 then {s with pc := s.pc+(-18#64)} else s.advance 2) = _
  rw [reg_zero]
  by_cases h : s.reg 13 = 0 <;> simp [h, BitVec.sub_eq_add_neg]

attribute [local irreducible] runDecoded in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem delta_iteration (s : CPU) (real : Bool) (oldMask : s.reg 15 = mask real) {n : Nat}
    (fits : n < 6) (count : s.reg 13 = BitVec.ofNat 64 (n+1)) :
    DeltaIteration s (deltaIteration s) real n := by
  let mid := runDecoded chooseDelta s
  have effect := delta_selected s real oldMask
  have countDown : mid.reg 13 = BitVec.ofNat 64 n := by
    rw [show mid.reg 13 = _ from effect.counter, count, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact BitVec.add_zero _
  change DeltaIteration s (deltaBranch.step mid) real n
  rw [branch_delta]
  by_cases final : n = 0
  · subst n
    rw [if_pos (show mid.reg 13 = 0 from countDown)]
    have pc : (mid.advance 2).pc = s.pc+20#64 := by
      rw [pc_advance, show mid.pc = _ from effect.pc, BitVec.add_assoc]; rfl
    exact ⟨(memory_advance _ _).trans effect.memory, (reg_advance _ _ _).trans effect.work,
      (reg_advance _ _ _).trans effect.input, (reg_advance _ _ _).trans effect.mask,
      (reg_advance _ _ _).trans countDown, pc⟩
  · have nz : mid.reg 13 ≠ 0 := by
      intro h
      have equal := congrArg BitVec.toNat (countDown.symm.trans h)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)] at equal
      exact final equal
    rw [if_neg nz]
    have pc : mid.pc-18#64 = s.pc := by rw [show mid.pc = _ from effect.pc, BitVec.add_sub_cancel]
    let next : CPU := {mid with pc := mid.pc-18#64}
    have mx : next.mem = mid.mem := rfl
    have rx (r : Reg) : next.reg r = mid.reg r := by
      change ({mid with pc := mid.pc-18#64} : CPU).reg r = mid.reg r
      rfl
    exact ⟨mx.trans effect.memory, (rx 11).trans effect.work, (rx 12).trans effect.input,
      (rx 15).trans effect.mask, (rx 13).trans countDown, pc.trans (if_neg final).symm⟩

structure DeltaGrant (s : CPU) : Prop where
  readWork : (Access.read (s.reg 11) .double).permitted s.mem = true
  readInput : (Access.read (s.reg 12) .double).permitted s.mem = true
  writeWork : (Access.write (s.reg 11) .double).permitted s.mem = true

private theorem delta_windows {s : CPU} (perms : DeltaGrant s) : SizedWindows 8 [11, 12] [11] s := by
  constructor
  · intro r h off _ width
    have zero : off = 0 := by omega
    subst off
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using perms.readWork
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using perms.readInput
  · intro r h off _ width
    have zero : off = 0 := by omega
    subst off
    have reg := List.mem_singleton.mp h
    subst r
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using perms.writeWork

private theorem delta_grants {s : CPU} (perms : DeltaGrant s) : DataGrants deltaPacket s := by
  have all : deltaPacket = deltaHead ++ deltaTail := by decide +kernel
  rw [all, data_grants_append]
  exact ⟨sized_phase_grants (delta_windows perms) (by decide +kernel), ⟨rfl, rfl, rfl, rfl, trivial⟩⟩

def deltaEvents (pc work input : Addr) : List (List Access) :=
  [[.fetch pc 2, .read work .double], [.fetch (pc+2#64) 2, .read input .double],
    [.fetch (pc+4#64) 2], [.fetch (pc+6#64) 2], [.fetch (pc+8#64) 2],
    [.fetch (pc+10#64) 2, .write work .double], [.fetch (pc+12#64) 2], [.fetch (pc+14#64) 2],
    [.fetch (pc+16#64) 2], [.fetch (pc+18#64) 2]]

theorem selection_load_accesses (s : CPU) (d r : Reg) (off : Addr) :
    (loadWord d r off).accesses s = [.fetch s.pc 2, .read (s.reg r + off) .double] := rfl

theorem selection_store_accesses (s : CPU) (r d : Reg) (off : Addr) :
    (saveWord r d off).accesses s = [.fetch s.pc 2, .write (s.reg d + off) .double] := rfl

theorem selection_xor_accesses (s : CPU) (d a b : Reg) :
    (xorWords d a b).accesses s = [.fetch s.pc 2] := rfl

theorem selection_and_accesses (s : CPU) (d a b : Reg) :
    (andWords d a b).accesses s = [.fetch s.pc 2] := rfl

set_option maxRecDepth 18000 in
private theorem delta_observes (s : CPU) : observations deltaPacket s = deltaEvents s.pc (s.reg 11) (s.reg 12) := by
  have all : deltaPacket = deltaHead ++ deltaTail := by decide +kernel
  rw [all, observations_append]
  have pc : (runDecoded deltaHead s).pc = s.pc+12#64 :=
    linear_run_pc deltaHead s (by decide +kernel)
  have tail : observations deltaTail (runDecoded deltaHead s) = (deltaEvents s.pc (s.reg 11) (s.reg 12)).drop 6 := by
    let mid := runDecoded deltaHead s
    change [[Access.fetch mid.pc 2], [.fetch (mid.pc+2#64) 2], [.fetch (mid.pc+2#64+2#64) 2],
      [.fetch (mid.pc+2#64+2#64+2#64) 2]] = _
    rw [show mid.pc = _ from pc]
    simp only [BitVec.add_assoc]
    rfl
  rw [tail]
  have head : observations deltaHead s = (deltaEvents s.pc (s.reg 11) (s.reg 12)).take 6 := by
    simp (config := {decide := true}) only [deltaHead, chooseDelta, List.take_succ_cons, List.take_zero, observations,
      selection_load_accesses, selection_store_accesses, selection_xor_accesses, selection_and_accesses, load_step, xor_step, and_step, reg_advance,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.pc_put, pc_advance, if_pos, if_neg, BitVec.add_zero, BitVec.add_assoc]
    rfl
  rw [head, List.take_append_drop]

theorem delta_replay {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (perms : DeltaGrant s) (pc : s.pc = base+186#64) :
    Replay riscvInstructions base s (deltaEvents s.pc (s.reg 11) (s.reg 12)) (deltaIteration s) := by
  have step := fragment_replay selection_image.1 pc (ctx.mapped.encoded .wrapper)
    (ctx.mapped.grants c .wrapper) (delta_grants perms)
  change Replay riscvInstructions base s (observations deltaPacket s) (runDecoded deltaPacket s) at step
  rw [delta_observes, deltaPacket, run_append] at step
  exact step

end Crypto.BlsFp2Sqrt.RISCV64
